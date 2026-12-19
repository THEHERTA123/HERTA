from pathlib import Path
import sys,os,json,zlib,base64,subprocess
from functools import lru_cache

# Usage: python3 buildprod.py BUILD_DIR /ABS/PATH/lean
# Requires buildsum.py in this script's directory. If BUILD_DIR does not exist,
# it is created and the full R2 row proof compiled in it before the column proof.
here=Path(__file__).resolve().parent
sm=here/'buildsum.py'
d=json.loads(zlib.decompress(base64.b64decode(sm.read_text().split('"""')[1])))
out=Path(sys.argv[1]).resolve(); lean=sys.argv[2] if len(sys.argv)>2 else 'lean'
mode=sys.argv[3] if len(sys.argv)>3 else 'all'
if not out.exists() and mode=='all':
    subprocess.run([sys.executable,str(sm),str(out),lean],check=True)
out.mkdir(parents=True, exist_ok=True);os.chdir(out)
os.environ['LEAN_PATH']='.'
def emit(name,src):
    path=Path(name+'.lean')
    bb=src.encode()
    if path.exists() and path.read_bytes()!=bb: raise RuntimeError('refusing to overwrite '+str(path))
    if not path.exists(): path.write_bytes(bb)
def compile(name):
    print(name,flush=True)
    subprocess.run([lean,'-j1','-s','65536','-o',name+'.olean',name+'.lean'],check=True)
emit('MinCore',d['core']); emit('PScan',d['pscan']); emit('PLogic',d['logic'])
pc=d['pscan'].split('fun w =>\n',1)[1].split('\nend Fmin')[0]
common='\nnamespace Fmin\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
emit('BlockLogic','import PLogic'+common+"""def point (t w : Nat) : Bool :=
"""+pc+"""
def testBlock (t lo len : Nat) : Bool :=
  (List.range len).any (fun i => point t (lo+i))
def No (t lo hi : Nat) : Prop :=
  ∀ w, lo ≤ w → w < hi → point t w = false
theorem blockNo (t lo len : Nat) (h : testBlock t lo len = false) : No t lo (lo+len) := by
  intro w a b
  cases e : point t w with
  | false => rfl
  | true =>
    have hb : testBlock t lo len = true := by
      apply List.any_eq_true.mpr
      exact ⟨w-lo,List.mem_range.mpr (by omega),by simpa [show lo+(w-lo)=w by omega] using e⟩
    simp_all
theorem joinNo {t a b c : Nat} (p : No t a b) (q : No t b c) : No t a c := by
  intro w lo hi
  by_cases hw : w < b
  · exact p w lo hw
  · exact q w (by omega) hi
theorem totalNo (t : Nat) (p : No t 0 (65519/(2*t)+1)) : pScan t = false := by
  cases e : pScan t with
  | false => rfl
  | true =>
    obtain ⟨w,hw,h⟩ := List.any_eq_true.mp (show (List.range (65519/(2*t)+1)).any (point t) = true from e)
    have hp := p w (Nat.zero_le _) (List.mem_range.mp hw)
    simp_all
end Fmin
""")
def par(names):
    if len(names)==1:return names[0]
    k=len(names)//2
    return '(joinNo '+par(names[:k])+' '+par(names[k:])+')'
def make(t):
    W=(65519//(2*t) if t else 0)+1
    lo=0;ops=0;names=[];srcs=[];g=0;files=[]
    def save():
        nonlocal g,srcs
        nm=f'C{t}x{g}';g+=1;files.append(nm)
        emit(nm,'import BlockLogic'+common+'\n'.join(srcs)+'\nend Fmin\n')
        srcs=[]
    for w in range(W):
        tw=t*w
        ops+=1+min(tw,1+(65519//tw if tw else 0))
        if ops<2600 and w+1<W and w-lo<400:continue
        hi=w+1;nm=f'n{t}b{lo}'; names.append(nm)
        srcs.append(f'theorem {nm} : No {t} {lo} {hi} := blockNo {t} {lo} {hi-lo} (by decide +kernel)')
        if len(srcs)>=10:save()
        lo=hi;ops=0
    if srcs:save()
    return files,'theorem t'+str(t)+' : pScan '+str(t)+' = false := totalNo _ '+par(names)
checks=[];groups=[];last=[]; extra=[]
for t in range(182):
    fs,r=make(t);groups.extend(fs);last+=fs;extra.append(r)
    if t%16==15 or t==181:
        nm='TT'+str(t);checks.append(nm)
        emit(nm,'\n'.join('import '+f for f in last)+common+'\n'.join(extra)+'\nend Fmin\n')
        last=[];extra=[]
r='(fun i => Fin.elim0 i)'
for j in reversed(range(182)):r='(Fin.cases t'+str(j)+' '+r+')'
emit('ColumnFinal','import CheckSum\n'+'\n'.join('import '+f for f in checks)+common+'open Friedman201810\ntheorem psmall : ∀ t : Fin 182, pScan t.val = false := '+r+'\n'+d['endP'])
if mode=='emit': sys.exit(0)
for name in ['MinCore','PScan','PLogic','BlockLogic']+groups+checks+['ColumnFinal']:
    if not Path(name+'.olean').exists(): compile(name)
