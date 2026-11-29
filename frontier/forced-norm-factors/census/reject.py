from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from subprocess import run
if len(sys.argv) != 2:
    raise SystemExit("usage: python3 reject.py RAW_LOG_DIRECTORY")
d = Path(sys.argv[1]).resolve()
checker = Path(__file__).with_name('verify.py')
with TemporaryDirectory() as tmp:
    t = Path(tmp)
    for f in list(d.glob('continuous-*.log')) + list(d.glob('replay-*.log')):
        if f.name != 'continuous-00.log':
            (t/f.name).symlink_to(f)
    lines=(d/'continuous-00.log').read_text().splitlines()
    candidates=[i for i,l in enumerate(lines) if l.startswith('candidate ')]
    i,j=candidates[:2]
    models=[
        ('missing shard', None, 'No such file'),
        ('duplicate candidate', lines[:i]+[lines[j]]+lines[i+1:], 'duplicate '),
        ('altered coverage', [x.replace('part=0/64','part=4/64') for x in lines], 'invalid coverage'),
        ('omit a candidate and adjust its shard total',
         [x.replace('through193=47','through193=46') for ix,x in enumerate(lines) if ix!=i],
         'forward/reverse disagreement')
    ]
    for name, modified, why in models:
        f=t/'continuous-00.log'
        if modified is not None:
            f.write_text('\n'.join(modified)+'\n')
        result=run([sys.executable,checker,t],capture_output=True,text=True)
        if not (result.returncode!=0 and why in result.stderr): raise ValueError((name,result.stderr))
        print('REJECTED',name)
