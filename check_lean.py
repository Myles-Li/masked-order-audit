"""Run the Lean file from source and check the reported dependencies."""
from pathlib import Path
import hashlib
import re
import subprocess
import sys

standard = {'propext','Classical.choice','Quot.sound'}


def inspect(source, output):
    declared = re.findall(r'^(?:lemma|theorem) (\w+)',source,re.M)
    requests = re.findall(r'^#print axioms (\w+)',source,re.M)
    if len(set(declared))!=72 or declared!=requests:
        raise ValueError("Expected one axiom check for each of the 72 declarations")
    if re.search(r'\b(sorry|admit|sorryAx|axiom|native_decide|unsafe|implemented_by)\b',source):
        raise ValueError("Unexpected declaration or proof escape in the source")
    found = re.findall(r"'Audit\.(\w+)' depends on axioms: \[(.*?)\]",output)
    if [name for name,_ in found]!=requests or re.search(r'error|warning|sorryAx',output):
        raise ValueError("Missing checks or unexpected Lean diagnostics")
    for name,deps in found:
        if set(deps.split(', '))-standard:
            raise ValueError(f"Unexpected axioms for {name}")
    return len(found)


def main():
    source = Path(__file__).with_name('Audit.lean').read_bytes()
    launcher = sys.argv[1:] or ['lean']
    print('Audit.lean SHA256',hashlib.sha256(source).hexdigest(),flush=True)
    proc = subprocess.run(launcher+['-j1','--stdin'],input=source,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    text = proc.stdout.decode('utf-8')
    print(text,end='')
    proc.check_returncode()
    count = inspect(source.decode('utf-8'),text)
    print(f"PASS. Checked {count} Lean axiom reports.")


if __name__=='__main__':
    main()
