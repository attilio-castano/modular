"""Check serialized evidence in a fresh process without any proof producer."""

from std.pathlib import Path
from std.sys import argv
from intent import goal
from evidence import parse, unpack
import admission
from model import graph, APPROVED
from obligations import route_claim
from review import review


def main() raises:
    var args = argv()
    var refute = len(args) == 7 and args[1] == "--refute"
    if len(args) != 4 and not refute:
        raise Error(
            "usage: replay [--refute original|candidate OUTPUT]"
            " PROJECTION REQUEST PROOF"
        )
    var at = 4 if refute else 1
    var pair = graph(args[at])
    var request = goal(args[at + 1])
    var proof = unpack(Path(args[at + 2]).read_text())
    if refute:
        if args[2] != "original" and args[2] != "candidate":
            raise Error("expected original or candidate")
        var output = Int(parse(args[3] + "\n", 1)[0])
        var g = route_claim(pair, request, output, args[2] == "candidate")
        if not admission.refute(proof, g).refuted():
            raise Error("unproved refutation")
        print("REFUTED", args[2], "output", output)
        return
    var result = review(pair, request, proof)
    if result.code != APPROVED:
        print("BLOCKED", result.code, result.reason, result.position)
        raise Error("proof did not establish the required propositions")
    print("ACCEPTED", len(proof.roots), "closed judgments")
