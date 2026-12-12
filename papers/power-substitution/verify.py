"""Reproduce the numerical checks for the power substitution note."""
import sys
from pathlib import Path
import subprocess
if sys.version_info < (3,9):
    raise SystemExit('Use Python 3.9 or newer.')
here = Path(__file__).resolve().parent/'checks'
for name in ('numbers','graphs'):
    actual = subprocess.check_output([sys.executable, '-I', '-B', 'check_'+name+'.py'], cwd=here, text=True)
    if actual != (here/(name+'.txt')).read_text():
        raise SystemExit('Output mismatch in '+name)
    print('Verified',name,flush=True)
