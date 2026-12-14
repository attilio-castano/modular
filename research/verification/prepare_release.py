"""Stage a local, source-only tour without a compiler or saved run."""

import hashlib
import json
import shutil
from pathlib import Path

from distribution import HERE, ROOT, archive, inventory, manifest, stage

VERSION = "v0.1.0"
DOWNLOAD = f"native-max-{VERSION}.zip"

# SHA-256 of the sorted SHA256SUMS records for the tested projection
# tour's 54 Mojo files, eight examples and mode. Keep prose independent.
REPLAY = "448d31fd617e336cdd98259b9f06f2ce06454ec5efd32cee3e6fa6a9ecd2a765"
DOCUMENTS = {
    "README.md",
    "APPENDIX.md",
    "showcase.html",
    "LICENSE",
    "Licenses/APACHE_LICENSE",
    "Licenses/MAX_LICENSE",
    "Licenses/Third-Party-Notices",
}


def check_replay(tour: Path) -> None:
    """Reject drift and any unexpected files before packaging."""
    docs = set()
    records = []
    for line in manifest(tour).splitlines(keepends=True):
        name = line.rstrip("\n").split("  ", 1)[1]
        if name in DOCUMENTS:
            docs.add(name)
        else:
            records.append(line)
    if docs != DOCUMENTS:
        raise ValueError("missing replay documentation or license text")
    if hashlib.sha256("".join(records).encode()).hexdigest() != REPLAY:
        raise ValueError("review the changed tour sources, examples or mode")


def prepare(output: Path) -> None:
    """Create an unpacked reader copy and a separate static site directory."""
    output.mkdir(parents=True)
    site = output / "site"
    site.mkdir()
    tour = output / "native-max"
    stage(tour, complete=False)
    shutil.copyfile(HERE / "REPLAY.md", tour / "README.md")
    notices = Path("Licenses/Third-Party-Notices")
    shutil.copyfile(ROOT / notices, tour / notices)
    check_replay(tour)
    target = site / DOWNLOAD
    archive(tour, target)
    package = inventory(target, None)
    (site / (DOWNLOAD + ".sha256")).write_text(
        f"{package['archive']}  {DOWNLOAD}\n", encoding="ascii"
    )
    record = {
        "version": VERSION,
        "file": DOWNLOAD,
        "mode": "projections",
        "replay_sha256": REPLAY,
        "archive_sha256": package["archive"],
        "examples_sha256": package["evidence"],
        "example_files": package["data_files"],
    }
    (site / "release.json").write_text(
        json.dumps(record, indent=2, sort_keys=True) + "\n", encoding="utf-8"
    )
