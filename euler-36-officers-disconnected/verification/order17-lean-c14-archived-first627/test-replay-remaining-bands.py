import hashlib
import importlib.util
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

path = Path(__file__).with_name("replay-remaining-bands.py")
spec = importlib.util.spec_from_file_location("bands", path)
bands = importlib.util.module_from_spec(spec)
spec.loader.exec_module(bands)


class Bands(unittest.TestCase):
    def setUp(self):
        self.tmp = TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.trace = Path(self.tmp.name) / "input.lrat"

    def scan(self, data, digest=None, limit=2):
        self.trace.write_bytes(data)
        return bands.scan(self.trace, digest or hashlib.sha256(data).hexdigest(), limit)

    def test_trace(self):
        data = b"3 1 0 1 0\n3 d 1 0\n5 0 2 3 0\n5 d 2 0\n"
        e = self.scan(data)
        self.assertEqual([x[0] for x in e], [3, 5])
        self.assertEqual(data[:e[-1][1]], b"3 1 0 1 0\n3 d 1 0\n5 0 2 3 0\n")
        self.assertEqual(e[-1][2], hashlib.sha256(data[:e[-1][1]]).hexdigest())

    def test_bad(self):
        for data in (b"4 1 0 1 0\n", b"4 0 -1 0\n", b"4 -3 0 1 0\n5 0 4 0\n",
                     b"4 0 1 0\n5 0 4 0\n", b"4 1 0 1 0\n4 0 1 0\n"):
            with self.subTest(data=data), self.assertRaises(ValueError):
                self.scan(data)
        with self.assertRaises(ValueError):
            self.scan(b"4 0 1 0\n", "a" * 64)

    def test_every_band(self):
        for case, (count, first, second) in bands.COUNTS.items():
            ids = [i if i < 127 else first + i - 127 if i < 255 else second + i - 255
                   for i in range(count)]
            records = bands.plan(case, [(row, i + 1, None) for i, row in enumerate(ids)], None)
            self.assertEqual(len(records), (count + 127) // 128)
            self.assertEqual(records[-1][:3], (f"C{case}KernelTerminal", "coreUnsat", count))
            for i, (name, theorem, end, _, src) in enumerate(records):
                self.assertEqual(end, min((i + 1) * 128, count))
                self.assertIn(f"#print axioms Euler.Batch.C{case}.{theorem}", src)
                if i:
                    self.assertIn(f"import {records[i - 1][0]}\n", src)
                    self.assertIn(f"Euler.Batch.C{case}.first128 {first} {ids[i*128 - 1]} {ids[end - 1]}", src)
                else:
                    self.assertIn(f"rup_through first128 {first}", src)
            self.assertEqual(len(bands.plan(case, [(x, i, None) for i, x in enumerate(ids)], 3)), 3)
            ids[255] += 1
            with self.assertRaises(ValueError):
                bands.plan(case, [(x, i, None) for i, x in enumerate(ids)], None)

    def test_cli_rejects_unpinned_core(self):
        core = self.trace.with_name("core.cnf")
        core.write_bytes(b"p cnf 1 0\n")
        out = self.trace.with_name("out")
        proc = subprocess.run([sys.executable, str(path), "15", str(core), str(self.trace), str(out)],
                              capture_output=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"wrong C15 core bytes", proc.stderr)
        self.assertFalse(out.exists())


if __name__ == "__main__":
    unittest.main()
