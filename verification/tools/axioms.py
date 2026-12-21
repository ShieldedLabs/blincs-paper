"""Check each module's list of audited roots against official Lean output."""
from pathlib import Path
import re
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
total = 0
reports = []
for line in Path('../tools/modules').read_text().splitlines():
    mod,count = line.split()
    f = Path(mod+'.lean')
    log = Path('../logs', f.stem+'.log')
    expected = len(re.findall(r'^#print axioms ', f.read_text(), re.M))
    audit = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", log.read_text(), re.M)
    if len(audit) != expected or expected != int(count):
        raise RuntimeError(f'{f} missing audits')
    for name, deps in audit:
        if deps and not set(deps.split(', ')) <= allowed:
            raise RuntimeError(f'{name} depends on {deps}')
    reports.append(log.read_text())
    total += expected
print(f'{total} axiom reports checked')
Path('axioms.txt').write_text(''.join(reports))
