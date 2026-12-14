// Optional offline check using an existing local Playwright installation.
const { chromium } = require("playwright");
const { pathToFileURL } = require("node:url");
const { createHash } = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

const file = path.resolve(process.argv[2]);
const directory = path.dirname(file);
const site = fs.existsSync(path.join(directory, "release.json"));
const tour = site ? path.join(directory, "..", "native-max") : directory;
const programs = path.join(tour, "programs");
const complete = fs.existsSync(programs);
const source = name => fs.readFileSync(path.join(programs, name), "utf8");

async function check(browser, width, colorScheme="light") {
  const context = await browser.newContext({
    viewport: { width, height: 830 }, offline: true, colorScheme,
  });
  const page = await context.newPage();
  page.setDefaultTimeout(4000);
  const errors = [];
  page.on("pageerror", e => errors.push(e.message));
  page.on("request", r => {
    if (!r.url().startsWith("file:")) errors.push(r.url());
  });
  await page.goto(pathToFileURL(file).href);
  const read = selector => page.innerText(selector);
  const click = async (group, value) => {
    const buttons = page.locator('[data-group="' + group + '"]');
    const selected = buttons.and(page.locator('[value="' + value + '"]'));
    await selected.click();
    assert.equal(await selected.getAttribute("aria-pressed"), "true");
    assert.equal(await buttons.and(page.locator('[aria-pressed="true"]')).count(), 1);
  };
  const sections = ["proof","fusion","reduction","handoff","guard","lessons","replay"];
  assert.deepEqual(await page.locator("section:visible").evaluateAll(items => items.map(i=>i.id)), sections);
  const ids = await page.locator("[id]").evaluateAll(items => items.map(i => i.id));
  assert.equal(ids.length, new Set(ids).size, "duplicate IDs");
  assert.equal(await page.locator("h1").count(), 1);

  async function inspect(name, selector) {
    const problems = await page.evaluate(() => {
      const bad = [];
      for (const svg of document.querySelectorAll(".plot")) {
        const frame = svg.getBoundingClientRect();
        const texts = [...svg.querySelectorAll("text")];
        texts.forEach((t,i) => {
          const r = t.getBoundingClientRect();
          if (r.left < frame.left-1 || r.right > frame.right+1 ||
              r.top < frame.top-1 || r.bottom > frame.bottom+1 ||
              texts.slice(0,i).some(u => {
                const s = u.getBoundingClientRect();
                return r.left<s.right && r.right>s.left && r.top<s.bottom && r.bottom>s.top;
              })) bad.push([svg.id,t.textContent]);
        });
      }
      if (document.documentElement.scrollWidth > innerWidth) bad.push("page overflows");
      return bad;
    });
    assert.deepEqual(problems, [], name + " at " + width);
    if (process.argv[3]) {
      if (selector) await page.locator(selector).evaluate(el=>el.scrollIntoView({block:"center"}));
      await page.screenshot({path:path.join(process.argv[3],name+"-"+width+"-"+colorScheme+".png")});
    }
  }

  await inspect("intro");
  await page.click(".jump summary");
  await page.click('nav a[href="#proof"]');
  assert.equal(await page.isVisible(".jump nav"),false);
  assert.ok(await page.locator("#proof h2").evaluate(h=>h.getBoundingClientRect().top>=55));
  const first = fs.readFileSync(path.join(tour,"first_proof.mojo"),"utf8");
  for (const [term,status] of [["back","ACCEPTED"],["same","MISMATCH"],["free","INVALID"]]) {
    await click("term",term);
    assert.equal(await read("#check-line"),"assert_equal(check(p, g), "+status+")");
    assert.ok(first.includes(await read("#check-line")));
    const proposal = (await read("#term-line")).slice("p.roots.append(".length,-1);
    assert.ok(first.includes(proposal));
    await inspect(term,"#proof .experiment");
  }

  for (const [field, pair] of [["index",["2","2"]],["fused",["2","10"]],["score",["10","10"]]]) {
    await click("field",field);
    assert.deepEqual([await read("#original"),await read("#candidate")],pair);
    assert.equal(await page.getAttribute("#field-out","data-fail"),String(field!=="index"));
  }
  await inspect("fusion","#fusion .experiment");
  assert.equal(await read("#accepted"),"1");
  await click("tree","skip");
  assert.deepEqual([await read("#score"),await read("#accepted")],["3","5"]);
  await inspect("tree","#reduction .experiment");
  for (const [slot, position, module] of [
    ["13","580","previous"],["12","579","generated"],["10","583","current"],
  ]) {
    await click("width",slot);
    assert.equal(await read("#position"),position);
    const call=await read("#call");
    assert.ok(call.includes("%arg"+slot+","));
    if (complete) assert.ok(source(module+".mlir").includes(call),call);
    await inspect(module,"#handoff .experiment");
    await page.check("#equal");
    assert.equal(await read("#position"),"580");
    assert.equal(await page.getAttribute("#width-out","data-fail"),String(slot!=="13"));
    await page.uncheck("#equal");
  }
  assert.equal(await read("#reference"),"8");
  assert.equal(await read("#shortcut"),"6");
  await inspect("mixed","#guard .experiment");
  await page.check("#unit");
  assert.equal(await read("#reference"),"6");
  assert.equal(await read("#shortcut"),"6");
  await page.uncheck("#unit");
  await click("row","prefill");
  assert.equal(await read("#shortcut"),"8");
  await click("row","live");
  assert.equal(await read("#shortcut"),"7");
  assert.equal(await page.isVisible("#prompt-control"),false);
  assert.equal(await read("#original"),"10");
  await page.click(".jump summary");
  await page.keyboard.press("Escape");
  assert.equal(await page.isVisible(".jump nav"),false);
  await page.click("a.run");
  await page.waitForURL("**#replay");
  for (const link of await page.locator("a").evaluateAll(links=>links.map(a=>a.getAttribute("href")))) {
    if (link.startsWith("#")) assert.ok(ids.includes(link.slice(1)),link);
    else if (site && link.startsWith("https://github.com/")) continue;
    else assert.ok(fs.existsSync(path.join(path.dirname(file),link)),link);
  }
  if (site) {
    await inspect("replay", "#replay");
    const release = JSON.parse(fs.readFileSync(path.join(directory, "release.json"), "utf8"));
    const download = page.locator(".actions a[download]");
    assert.equal(await download.getAttribute("href"), release.file);
    if (width === 1440) {
      const [zip] = await Promise.all([page.waitForEvent("download"), download.click()]);
      assert.equal(zip.suggestedFilename(), release.file);
      const hash = createHash("sha256").update(fs.readFileSync(await zip.path())).digest("hex");
      assert.equal(hash, release.archive_sha256);
    }
    await page.click('.actions a[href="source.html"]');
    assert.equal(await page.locator(".files a").count(), 54);
    await inspect("source", "h1");
    await page.click('main p a[href="first_proof.html"]');
    assert.equal(await page.textContent(".listing code"), first);
    await inspect("listing", "h1");
    await page.click('nav a[href="guide.html"]');
    assert.ok((await read("main")).includes("mojo run demo.mojo"));
    await inspect("guide", "h1");
    await page.click('main a[href="appendix.html"]');
    assert.equal(await page.locator("main table").count(), 2);
    await inspect("appendix", "h1");
    await page.click('main a[href="index.html"]');
    assert.ok(await page.isVisible("#proof-code"));
  }
  assert.deepEqual(errors,[]);
  await context.close();
}

(async function () {
  const browser = await chromium.launch({
    executablePath: process.env.PLAYWRIGHT_CHROMIUM_EXECUTABLE,
    args: ["--disable-background-networking"],
  });
  try {
    await check(browser,768,"dark");
    for (const width of [1440,1024,820,390,375,320]) await check(browser,width);
    console.log("PASS article, five interactions, anchors and diagrams on seven layouts");
    if (complete) {
      const edit = JSON.parse(source("edits/index.json"))[12];
      assert.equal(edit.conditional, true);
      assert.deepEqual([edit.source, edit.field], ["chain", 2]);
      const hex = text => Buffer.from(text).toString("hex").toUpperCase();
      const changed = source("chain.mlir").replace(
        hex("(var_____3, var_____7, var_____9)"),
        hex("(var_____3, var_____9, var_____9)")
      );
      assert.equal(createHash("sha256").update(changed).digest("hex"), edit.module);
      assert.deepEqual(edit.row, [3, 1, 0, 3, 5]);
      assert.deepEqual([edit.actual, edit.expected], [1, 3]);
      console.log("PASS displayed operand bindings and mixed row match the full bundle");
    }
  } finally {
    await browser.close();
  }
})().catch(e => {console.error(e);process.exitCode=1});
