"""Check the unpacked reader experience using only Python's standard library."""

import json
import sys
import tempfile
import unittest
from pathlib import Path
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from distribution import HERE, ROOT, digest, manifest
from prepare_release import DOWNLOAD, check_replay, prepare


class ReleaseTest(unittest.TestCase):
    def test_reader_copy(self) -> None:
        with tempfile.TemporaryDirectory(prefix="Mojo reader ") as work:
            folder = Path(work) / "release"
            prepare(folder)
            with self.assertRaises(FileExistsError):
                prepare(folder)
            site = folder / "site"
            package = site / DOWNLOAD
            second = Path(work) / "repeat"
            prepare(second)
            self.assertEqual(
                package.read_bytes(), (second / "site" / DOWNLOAD).read_bytes()
            )
            record = json.loads((site / "release.json").read_text())
            self.assertEqual(record["archive_sha256"], digest(package))
            self.assertEqual(
                (site / (DOWNLOAD + ".sha256")).read_text(),
                f"{digest(package)}  {DOWNLOAD}\n",
            )
            fresh = Path(work) / "unpacked copy"
            with ZipFile(package) as z:
                z.extractall(fresh)
            copy = fresh / "native-max"
            self.assertEqual((copy / "SHA256SUMS").read_text(), manifest(copy))
            self.assertEqual((copy / "mode").read_text(), "projections\n")
            self.assertEqual(len(list(copy.glob("*.mojo"))), 54)
            self.assertEqual(len(list((copy / "examples").iterdir())), 8)
            for name in (
                "showcase.html",
                "APPENDIX.md",
                "first_proof.mojo",
                "demo.mojo",
            ):
                self.assertEqual(digest(copy / name), digest(HERE / name))
            self.assertEqual(
                digest(copy / "README.md"), digest(HERE / "REPLAY.md")
            )
            for name in (
                "LICENSE",
                "Licenses/APACHE_LICENSE",
                "Licenses/MAX_LICENSE",
                "Licenses/Third-Party-Notices",
            ):
                self.assertEqual(digest(copy / name), digest(ROOT / name))
            check_replay(copy)
            for name in (
                "kernel.mojo",
                "examples/aba.request",
                "mode",
                "extra.mlir",
            ):
                with self.subTest(name=name):
                    file = copy / name
                    saved = file.read_bytes() if file.exists() else None
                    file.write_bytes(b"changed")
                    with self.assertRaises(ValueError):
                        check_replay(copy)
                    if saved is None:
                        file.unlink()
                    else:
                        file.write_bytes(saved)


if __name__ == "__main__":
    unittest.main()
