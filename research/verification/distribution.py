"""One reproducible source bundle and separate, producer-free build trees."""

from __future__ import annotations

import hashlib
import shutil
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile, ZipInfo

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FUSION = HERE / "max/fusion"
DECODING = HERE / "max/decoding"
CORE = HERE / "core"
MATH = HERE / "mathematics"
MAX = HERE / "max"

# The compile test runs with just the named modules in temporary directories.
COMMON = ((CORE, "syntax kernel evidence"), (MAX, "intent admission"))
MAP = (*COMMON, (FUSION, "model obligations review replay"))
DRIVER = (
    *COMMON,
    (MATH, "logic arithmetic schedule sequences scatter"),
    (
        DECODING,
        "contracts budget driver effects handoff marker "
        "projection rejection response bindings execution fingerprint native_block",
    ),
)

BLOCK = (*DRIVER, (DECODING, "review_block"))
INSPECT = (*DRIVER, (HERE / "tests", "inspect_store"))
TOUR = (
    *MAP,
    *BLOCK,
    (FUSION, "calibration"),
    (HERE, "demo first_proof"),
    (HERE / "tests", "inspect_store store_proofs"),
    (
        MATH,
        "capacity_proof deduction increment_proof order scatter_proof tree_examples tree_proof",
    ),
    (
        DECODING,
        "bounds budget_proof certify construct effect_proof "
        "extremum handoff_proof limits marker_proof refute response_proof "
        "scan_proof slicing range_proof",
    ),
)


def copy_modules(dest: Path, *groups: tuple[Path, str]) -> None:
    dest.mkdir(exist_ok=True)
    for folder, names in groups:
        for name in names.split():
            source = folder / f"{name}.mojo"
            target = dest / source.name
            if target.exists():
                if target.read_bytes() != source.read_bytes():
                    raise ValueError(f"conflicting modules for {name}")
            else:
                shutil.copyfile(source, target)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def copy_licenses(dest: Path) -> None:
    for name in ("LICENSE", "Licenses/APACHE_LICENSE", "Licenses/MAX_LICENSE"):
        (dest / name).parent.mkdir(exist_ok=True)
        shutil.copyfile(ROOT / name, dest / name)


def stage(dest: Path, *, complete: bool) -> None:
    """No archive or previously run experiment is needed to stage the tour."""
    dest.mkdir()
    copy_modules(dest, *TOUR)
    copy_licenses(dest)
    shutil.copyfile(HERE / "PORTABLE.md", dest / "README.md")
    for name in ("APPENDIX.md", "showcase.html"):
        shutil.copyfile(HERE / name, dest / name)
    (dest / "mode").write_text("modules\n" if complete else "projections\n")
    if complete:
        shutil.copyfile(
            HERE / "tests/replay_edits.py", dest / "replay_edits.py"
        )
    examples = dest / "examples"
    examples.mkdir()
    for folder, names in (
        (
            FUSION,
            "aba.request si32.graph si32.proof both-score.graph both-score.refutation",
        ),
        (DECODING, "driver_dynamic.graph wrong_position.graph one.request"),
    ):
        for name in names.split():
            shutil.copyfile(folder / "examples" / name, examples / name)


def manifest(source: Path) -> str:
    """Fingerprint every regular member in a newly staged source tree."""
    entries = []
    for file in sorted(source.rglob("*")):
        if file.is_symlink():
            raise ValueError(f"unexpected link in source bundle {file}")
        if file.is_file() and file != source / "SHA256SUMS":
            entries.append(
                f"{digest(file)}  {file.relative_to(source).as_posix()}\n"
            )
    return "".join(entries)


def archive(source: Path, target: Path) -> None:
    """Ship sorted, checked sources with fixed times and ordinary Unix modes."""
    sums = source / "SHA256SUMS"
    expected = manifest(source)
    if sums.exists():
        if sums.read_text() != expected:
            raise ValueError("staged sources changed during tests")
    else:
        sums.write_text(expected)
    with ZipFile(target, "x") as archive:
        for record in [*expected.splitlines(), f"{digest(sums)}  SHA256SUMS"]:
            checksum, name = record.split("  ", 1)
            data = (source / name).read_bytes()
            if hashlib.sha256(data).hexdigest() != checksum:
                raise ValueError(f"changed archive input {name}")
            info = ZipInfo(source.name + "/" + name)
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compress_type=ZIP_DEFLATED)


def inventory(path: Path, edits_sha256: str | None) -> dict:
    """Check every member and fingerprint the data independently of the ZIP."""
    payload = hashlib.sha256()
    count = length = 0
    index = None
    with ZipFile(path) as bundle:
        prefix = "native-max/"
        sums = prefix + "SHA256SUMS"
        members = {sums}
        for line in sorted(bundle.read(sums).decode().splitlines()):
            expected, name = line.split("  ", 1)
            member = prefix + name
            data = bundle.read(member)
            if (
                member in members
                or hashlib.sha256(data).hexdigest() != expected
            ):
                raise ValueError(f"invalid archive member {name}")
            members.add(member)
            if name.startswith(("examples/", "transaction/", "programs/")):
                count += 1
                length += len(data)
                if name == "programs/edits/index.json":
                    # Keep the patch list separate to match the original ledger.
                    index = expected
                else:
                    payload.update((line + "\n").encode())
        names = bundle.namelist()
        if not count or members != set(names) or len(members) != len(names):
            raise ValueError("missing, extra or duplicate archive members")
    if index != edits_sha256:
        raise ValueError("edit index differs from the measured inputs")
    return {
        "archive": digest(path),
        "evidence": payload.hexdigest(),
        "data_files": count,
        "data_bytes": length,
    }
