"""Write one untrusted proof DAG. Success here authorizes nothing."""

from std.pathlib import Path
from std.sys import argv
from intent import goal
from evidence import encode, parse
from projection import decode, MAX_WORDS
import construct
import refute
import effect_proof
import handoff
import handoff_proof


def _gathers(pair: String) raises -> Tuple[Bool, Bool]:
    if pair not in [
        "select/select",
        "select/direct",
        "direct/select",
        "direct/direct",
    ]:
        raise Error("expected CHAIN/SCAN with select or direct for each")
    return pair.startswith("direct/"), pair.endswith("/direct")


def _claim() raises:
    var args = argv()
    if len(args) == 3 and args[2] == "marker":
        print(encode(construct.claim("marker")))
        return
    if len(args) not in [4, 5] or args[2] == "marker":
        raise Error("expected count|tokens|driver|handoff [CHAIN/SCAN] REQUEST")
    var request = goal(args[len(args) - 1])
    if len(request) != 1 or request[0] != 0:
        raise Error("expected a single source 0")
    if len(args) == 5:
        if args[2] not in ["driver", "handoff"]:
            raise Error("this claim has no gather")
        var left, right = _gathers(args[3])
        print(encode(construct.claim(args[2], left, right)))
    else:
        print(encode(construct.claim(args[2])))


def main() raises:
    var args = argv()
    if len(args) == 5 and args[1] == "--adapt":
        if args[2] not in ["driver", "handoff"]:
            raise Error("expected --adapt driver|handoff GRAPH REQUEST")
        var request = goal(args[4])
        var g = decode(parse(Path(args[3]).read_text(), MAX_WORDS), request)
        print(encode(construct.claim(args[2], hint=g.post)))
        return
    if len(args) >= 2 and args[1] == "--claim":
        _claim()
        return
    if len(args) == 4 and args[1] in ["--refute-count", "--refute-position"]:
        var request = goal(args[3])
        var g = decode(parse(Path(args[2]).read_text(), MAX_WORDS), request)
        if args[1] == "--refute-count":
            print(encode(refute.weighted_count(g, request[0])))
        else:
            print(encode(effect_proof.refute_position(g.post, 1)))
        return
    if len(args) == 3 and args[1] == "--refute-width":
        if args[2] not in ["current", "generated"]:
            raise Error("expected current or generated width")
        var choice = (
            handoff.CURRENT if args[2] == "current" else handoff.GENERATED
        )
        print(encode(handoff_proof.refutation(choice)))
        return
    raise Error("expected --claim, --adapt or a refutation")
