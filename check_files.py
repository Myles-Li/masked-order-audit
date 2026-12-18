"""Verify the files listed in the distribution manifest (Python 3.10+)."""
import hashlib
from pathlib import Path
import re

here = Path(__file__).resolve().parent
seen = set()
for line in (here / 'SHA256SUMS').read_text(encoding='ascii').splitlines():
    match = re.fullmatch(r'([0-9a-f]{64})  ([A-Za-z0-9._/-]+)', line)
    if not match:
        raise SystemExit('Invalid manifest entry')
    digest, name = match.groups()
    if name in seen or name == 'SHA256SUMS':
        raise SystemExit('Invalid manifest entry')
    seen.add(name)
    file = here
    for part in name.split('/'):
        if part in {'', '.', '..'}:
            raise SystemExit('Invalid path component')
        file = file / part
        if file.is_symlink() or not file.resolve().is_relative_to(here):
            raise SystemExit(f'Invalid path for {name}')
    if not file.is_file() or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
        raise SystemExit(f'Check failed for {name}')
if not seen:
    raise SystemExit('Empty manifest')
print(f'Verified {len(seen)} files.')
