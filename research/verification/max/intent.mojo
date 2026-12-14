"""Caller intent travels separately from both proof and program."""

from std.pathlib import Path
from evidence import parse

comptime MAX_COUNT = 256


def goal(path: String) raises -> List[Int]:
    """The expected sources are in a separate caller-owned file."""
    var ids = List[Int]()
    for source in parse(Path(path).read_text(), MAX_COUNT):
        ids.append(Int(source))
    return ids^
