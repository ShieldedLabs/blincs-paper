"""Check each module's list of audited roots against official Lean output."""
from pathlib import Path
import re
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
total = 0
for f in sorted(Path('.').glob('*.lean')):
    log = Path('../logs', f.stem+'.log')
    if not log.exists():
        continue
    expected = len(re.findall(r'^#print axioms ', f.read_text(), re.M))
    audit = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", log.read_text(), re.M)
    if len(audit) != expected:
        raise RuntimeError(f'{f} missing audits')
    for name, deps in audit:
        if deps and not set(deps.split(', ')) <= allowed:
            raise RuntimeError(f'{name} depends on {deps}')
    total += expected
print(f'{total} axiom reports checked')
if total != 229:
    raise RuntimeError('Unexpected suite size')
