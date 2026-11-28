import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class AuditBoardTest(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        root = Path(directory.name)
        self.script = root / "scripts" / "audit_board.py"
        self.script.parent.mkdir()
        shutil.copyfile(Path(__file__).with_name("audit_board.py"), self.script)
        research = root / "research"
        research.mkdir()
        self.lock = research / "statements.lock"
        self.board = research / "WHITEBOARD.md"
        self.audit = research / "audit.txt"
        self.lock.write_text("Andrica.example 123\n")
        self.board.write_text("## Open Stubs\n")
        self.record = "AUDIT proved Andrica.example 123 Andrica.Example\n"
        self.summary = "AUDIT SUMMARY proved=1 stub=0 lowtrust=0 violations=0\n"
        self.audit.write_text(self.record + self.summary)

    def check(self, *options):
        return subprocess.run(
            [sys.executable, self.script, self.audit, *options],
            capture_output=True, text=True,
        )

    def test_intact_audit(self):
        result = self.check()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("Locked hashes verified : 1", result.stdout)

    def test_missing_or_empty_lock(self):
        self.lock.unlink()
        self.assertNotEqual(self.check().returncode, 0)
        self.lock.write_text("# No entries\n")
        self.assertNotEqual(self.check().returncode, 0)

    def test_missing_board_or_stub_section(self):
        self.board.unlink()
        self.assertNotEqual(self.check().returncode, 0)
        self.board.write_text("# Historical notes\n")
        self.assertNotEqual(self.check().returncode, 0)

    def test_incomplete_audit_cannot_pin(self):
        pending = "Andrica.example PIN_ON_FIRST_AUDIT\n"
        self.lock.write_text(pending)
        for summary in ("", self.summary.replace("proved=1", "proved=2"), self.summary * 2):
            with self.subTest(summary=summary):
                self.audit.write_text(self.record + summary)
                self.assertNotEqual(self.check("--pin-unpinned").returncode, 0)
                self.assertEqual(self.lock.read_text(), pending)
        self.audit.write_text(self.record + self.summary)
        self.assertEqual(self.check("--pin-unpinned").returncode, 0)
        self.assertEqual(self.lock.read_text(), "Andrica.example 123\n")


if __name__ == "__main__":
    unittest.main()
