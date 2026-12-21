"""Check each module's list of audited roots against official Lean output."""
from pathlib import Path
import re,sys
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
total = 0
reports = []
suite = Path(sys.argv[1] if len(sys.argv)>1 else '../tools/modules')
for line in suite.read_text().splitlines():
    mod,count = line.split()
    f = Path(mod+'.lean')
    log = Path('../logs', f.stem+'.log')
    expected = len(re.findall(r'^#print axioms ', f.read_text(), re.M))
    audit = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", log.read_text(), re.M)
    if len(audit) != expected or expected != int(count):
        raise RuntimeError(f'{f} missing audits')
    for name, deps in audit:
        if deps and not set(re.split(r',\s*',deps)) <= allowed:
            raise RuntimeError(f'{name} depends on {deps}')
    reports.append(log.read_text())
    total += expected
print(f'{total} axiom reports checked')
Path(sys.argv[2] if len(sys.argv)>2 else 'axioms.txt').write_text(''.join(reports))
