"""Verify this Lean project. The driver is shared by all three projects."""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parent))
from lean_verify import verify

if __name__ == '__main__':
    verify(ROOT)
