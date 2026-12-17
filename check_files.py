"""Verify the files in the distribution from any directory (Python 3.10+)."""
import hashlib
from pathlib import Path

here = Path(__file__).resolve().parent
seen = set()
for line in (here/'SHA256SUMS').read_text(encoding='ascii').splitlines():
    digest,name = line.split('  ',1)
    if not name or name in seen or Path(name).name != name or name in {'.','..'}:
        raise SystemExit('Invalid manifest entry')
    seen.add(name)
    file = here/name
    if file.is_symlink() or hashlib.sha256(file.read_bytes()).hexdigest()!=digest:
        raise SystemExit(f'Check failed for {name}')
print(f'Verified {len(seen)} files.')
