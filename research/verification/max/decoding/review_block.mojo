"""Admit a complete symbolic handoff. No command releases a weaker claim."""

from std.pathlib import Path
from std.sys import argv, stderr
from intent import goal
from syntax import Terms
import admission
from native_block import project, rollback_source
import handoff
from projection import decode, Project
import contracts


def request_from(path: String) raises -> List[Int]:
    try:
        return goal(path)
    except error:
        print(admission.UNSUPPORTED, file=stderr)
        raise error


def width_from(path: String) raises -> Int:
    var raw = Path(path).read_text()
    try:
        return rollback_source(raw)
    except error:
        print(admission.UNSUPPORTED, file=stderr)
        raise error


def programs(before: String, after: String) raises -> List[Int32]:
    try:
        return project(before, after)
    except error:
        print(admission.UNSUPPORTED, file=stderr)
        raise error


def observed(words: List[Int32], request: List[Int]) raises -> Project:
    try:
        return decode(words, request)
    except error:
        print(admission.UNSUPPORTED, file=stderr)
        raise error


def _verify(
    name: String, proof: String, required: Terms, candidate: String = ""
) raises:
    var result = admission.replay(Path(proof).read_text(), required)
    if not result.allows():
        print(result.kind, file=stderr)
        raise Error("proof did not establish the requested claim")
    if candidate:
        print(candidate, end="")
    else:
        print("VERIFIED", name, len(required.roots), result.nodes)


def _claim(release: Bool) raises:
    var args = argv()
    if not release and len(args) == 4 and args[2] == "marker":
        _verify("marker", args[3], contracts.marker_claim())
        return
    # The caller selects the scope. The only releasing scope is fixed here.
    var at = 2 if release else 3
    var name = String("handoff") if release else String(args[2])
    if name not in ["count", "tokens", "driver", "handoff"] or (
        len(args) != at + 4 + Int(name == "handoff")
    ):
        print(admission.UNSUPPORTED, file=stderr)
        raise Error(
            "expected --check marker PROOF | --check count|tokens|driver"
            " CHAIN SCAN REQUEST PROOF | --check handoff/--release"
            " CHAIN SCAN NEXT REQUEST PROOF"
        )
    var before = Path(args[at]).read_text()
    var after = Path(args[at + 1]).read_text()
    var width = -1
    if name == "handoff":
        width = width_from(args[at + 2])
        at += 1
    var request = request_from(args[at + 2])
    var g = observed(programs(before, after), request)
    var required = contracts.requested(g, request, name, width)
    _verify(name, args[at + 3], required, after if release else "")


def main() raises:
    var args = argv()
    if len(args) >= 2 and args[1] in ["--check", "--release"]:
        if len(args) < 3:
            print(admission.UNSUPPORTED, file=stderr)
            raise Error("missing claim")
        _claim(args[1] == "--release")
        return
    if len(args) == 3 and args[1] == "--width":
        var slot = width_from(args[2])
        if slot == handoff.PREVIOUS:
            print("%arg13 prev_draft_tokens.shape[1]")
        elif slot == handoff.CURRENT:
            print("%arg10 curr_draft_tokens.shape[1]")
        else:
            print("%arg12 prev_generated_draft_tokens.shape[1]")
        return
    if len(args) == 4 and args[1] == "--refute-width":
        var selected = width_from(args[2])
        var text = Path(args[3]).read_text()
        var claim = handoff.width_claim(selected)
        var denial = admission.replay(text, claim, True)
        if not denial.refuted():
            print(denial.kind, file=stderr)
            raise Error("width refutation failed")
        print("REFUTED", len(claim.roots), denial.nodes)
        return
    if len(args) == 4 and args[1] == "--project":
        var words = programs(
            Path(args[2]).read_text(), Path(args[3]).read_text()
        )
        _ = observed(words, [0])
        var line = String(words[0])
        for i in range(1, len(words)):
            line.write(" ", words[i])
        print(line)
        return
    if len(args) == 6 and args[1] in ["--refute-count", "--refute-position"]:
        var request = request_from(args[4])
        var g = observed(
            programs(Path(args[2]).read_text(), Path(args[3]).read_text()),
            request,
        )
        var count = args[1] == "--refute-count"
        var claim = contracts.weighted_count(
            g, request[0]
        ) if count else contracts.position(g, 1)
        var denial = admission.replay(Path(args[5]).read_text(), claim, True)
        if not denial.refuted():
            print(denial.kind, file=stderr)
            print("BLOCKED", denial.status)
            raise Error("refutation failed")
        print("REFUTED", len(claim.roots), denial.nodes)
        return
    print(admission.UNSUPPORTED, file=stderr)
    raise Error(
        "expected --check, --release, --project, --width or a refutation"
    )
