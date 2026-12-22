"""Offline integrity, direct exact-cover and independent proof replay tests."""
import subprocess,sys,os,tempfile,json,hashlib,re
from pathlib import Path
D=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def audit():
    if not __debug__: raise SystemExit("Run without -O")
    if (D/'SHA256SUMS').exists():
        for l in (D/'SHA256SUMS').read_text().splitlines():
            sha,f=l.split('  ',1)
            assert digest(D/f)==sha,f
        print('PASS manifest',flush=True)
    n=0
    for p in sorted(D.glob('*.lean')):
        s=(D/('kernel-'+p.stem+'.txt')).read_text('utf8')
        assert digest(p) in s and 'replaying '+p.stem in s and 'sorryAx'not in s
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b',p.read_text('utf8'))
        n+=int(re.search(r'PASS (\d+) theorems',s)[1])
    assert n==9
    print('PASS 9 named theorems, source hash and Lean kernel replay record.',flush=True)
    subprocess.run([sys.executable,'-B','enumerate_boxes.py'],cwd=D,check=True)
    r=(D/'proof.ndjson').read_bytes()
    keys={}
    axioms=[]; checked=[]
    for line in r.splitlines():
        e=json.loads(line)
        if 'in' in e:
            node=e.get('str',e.get('num'))
            if node:keys[e['in']]=(keys.get(node['pre'],'')+'.'+str(node.get('str',node.get('i')))).strip('.')
        if 'thm'in e:checked.append(keys[e['thm']['name']])
        if 'axiom'in e:axioms.append(keys[e['axiom']['name']])
    assert 'Projection.fixedVolume' in checked and 'Projection.disappears' in checked
    assert set(axioms)<=set(['propext','Classical.choice','Quot.sound'])
    print('PASS proof export contains both statements. Exported axioms',axioms,flush=True)
    subprocess.run([sys.executable,"-B","independent_seeds.py"],cwd=D,check=True)
    if '--portable'in sys.argv:return
    tool=os.environ.get('TILING_NANODA','nanoda_bin.exe' if os.name=='nt' else 'nanoda_bin')
    with tempfile.TemporaryDirectory() as t:
        p=Path(t);out=p/'readback.txt';out.touch()
        cfg=json.loads((D/'nanoda.json').read_bytes())
        assert cfg['unpermitted_axiom_hard_error'] and not cfg.get('unsafe_permit_all_axioms')
        assert sorted(cfg['permitted_axioms'])==sorted(['Classical.choice','Quot.sound','propext'])
        (p/'nanoda.json').write_text(json.dumps(cfg))
        (p/'proof.ndjson').write_bytes(r)
        a=subprocess.run([tool,'nanoda.json'],cwd=p,capture_output=True)
        assert not a.returncode and b'no errors' in a.stdout+a.stderr
        assert out.read_text('utf8')==(D/'readback.txt').read_text('utf8')
        print('PASS fresh Nanoda replay and statement check.',flush=True)
        # A negative control: substitute the proposition for its proof.
        lines=r.splitlines(keepends=True)
        for i,l in enumerate(lines):
            if b'"thm":' in l:
                d=json.loads(l)
                if keys[d['thm']['name']]=='Projection.fixedVolume':
                    d['thm']['value']=d['thm']['type']
                    lines[i]=json.dumps(d,separators=(',',':')).encode()+b'\n'
                    break
        else:raise AssertionError()
        (p/'proof.ndjson').write_bytes(b''.join(lines))
        a=subprocess.run([tool,'nanoda.json'],cwd=p,capture_output=True)
        assert a.returncode and b'no errors' not in a.stdout+a.stderr
        print('PASS altered proof rejected by Nanoda.',(a.stdout+a.stderr)[:195].decode(errors='replace'))
if __name__=='__main__':audit()
