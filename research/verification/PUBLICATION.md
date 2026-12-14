# Prepare the article and replay ZIP

The site is a static directory. The preparation commands below write
locally and never push a branch, create a release or enable hosting.
They do not compile Mojo or MAX.

## Reader edition v0.1.0

The [replay guide](REPLAY.md) covers the one-step proof, the four
experiments and a deliberate challenge to a recorded proof. This edition
starts at the graph projections. It omits compiler captures, generated
modules, binaries, the full mutation archive and local discussion drafts.
See [the evidence guide](PROVENANCE.md) for the separate compiler runs.

The browser illustrations show recorded decisions. Each source page is
rendered from a file in the ZIP. Readers who run the Mojo commands check
the proofs locally. Only site preparation uses Markdown rendering.

## Prepare a fresh directory

From `research/verification/`, use Python 3.12 or later with
`markdown-it-py` available (tested with 4.2.0). Choose a new output path
for each run. To run the standard-library packaging test alone, use
the first command.

```sh
python3 -BS tests/test_release.py
python3 -B prepare_site.py --out out/edition
```

Open `out/edition/site/index.html` directly. The site works under a
project subpath and with networking disabled. The optional browser test
uses a local Playwright installation with Chromium.

```sh
node tests/showcase.cjs out/edition/site/index.html
node tests/showcase.cjs out/edition/native-max/showcase.html
```

The first check exercises the download, the source browser and the links
between the article, guide and appendix. The second exercises the article
as an offline reader sees it after unpacking.

## Check the files

The site contains `native-max-v0.1.0.zip`, its `.sha256` sidecar and
`release.json`. Save the ZIP and sidecar together. From that directory,
on macOS, run the following with a fresh extraction directory.

```sh
shasum -a 256 -c native-max-v0.1.0.zip.sha256
unzip -q native-max-v0.1.0.zip -d reader
cd reader/native-max
shasum -a 256 -c SHA256SUMS
```

[The packager](prepare_release.py) starts from the same source manifest
as the compiler experiments. It pins the tested projection tour by
hashing the ordered `SHA256SUMS` lines for 54 Mojo files, eight example
files and `mode`, including their line endings. The article, guide,
appendix and notices have their own entries in the complete manifest.
Changing the prose changes the ZIP digest while leaving the replay
digest intact. Keep the [historical measurements](measurements.json)
and their archive checks separate.

## Hosting boundary

The intended GitHub Pages source is the root of a dedicated `gh-pages`
branch containing only the contents of `site/`, including `.nojekyll`.
There is no automatic deployment workflow. The adjacent `native-max/`
directory is a local reader copy. Never use the parent output directory
or the full Modular checkout as the site root.

Once a public fork revision exists, the optional `--fork` argument takes
its GitHub URL ending in `/tree/<40-character-commit>/research`. The
generator adds that link to the article and source index. Without it,
the entire reading path works locally. The discussion link and public
article URL depend on the eventual hosting destinations.

The release candidate includes the repository license, both component
license texts and third-party notices. Check the applicable terms for
separate distribution of the ZIP before sharing it. The intended
source contribution remains in the Modular fork.
