#!/usr/bin/env python3
"""Serial, fresh-directory, source-only Lean reproduction. Never downloads tools or uses project caches."""
from pathlib import Path
import argparse,hashlib,json,os,re,shutil,subprocess,sys,time,threading,signal
from toolchain import sha,inventory
D=Path(__file__).resolve().parent
def require(x,reason):
 if not x:raise SystemExit(reason)
def j(n):return json.loads((D/n).read_text())
def deps(p):
 a=[];builtin=[]
 for row in p.read_text().splitlines():
  if re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+',row):
   k=re.fullmatch(r'\s*(?:(?:public|private|meta)\s+)*import\s+([\w.]+)\s*(?:--.*)?',row);require(k,(str(p),row));n=k[1]
   (builtin if n.split('.')[0] in {'Std','Lean','Init'} else a).append(n)
 return a,builtin
parser=argparse.ArgumentParser(description=__doc__);parser.add_argument('--check-only',action='store_true',help='audit source and toolchain without invoking the proof driver');parser.add_argument('--lean',type=Path,required=True,help='absolute path to the pinned official Linux x86_64 lean');parser.add_argument('--output',type=Path,help='new output directory, outside this source kit');args=parser.parse_args()
require(sys.version_info>=(3,11),'Python 3.11+ required'); F=j('REPLAY.json');G=j('GRAPH.json');T=j('TOOLCHAIN.json');M=D/'SHA256SUMS'
hashed=set()
for row in M.read_text().splitlines():
 dg,rel=row.split('  ',1);p=D/rel;require(D in p.resolve().parents and p.is_file() and sha(p)==dg,'source-kit hash mismatch: '+rel);hashed.add(p)
allfiles={p for p in D.rglob('*') if p.is_file() and p.name!='SHA256SUMS' and '__pycache__' not in p.parts}
require(allfiles==hashed,('missing/unexpected kit files',list(allfiles^hashed)[:8]));require(not any(p.suffix in {'.olean','.o','.a','.so','.ir','.ilean'} or '.olean.' in p.name for p in allfiles),'pack contains non-source project input')
order=(D/'ORDER.txt').read_text().splitlines();require(len(order)==len(set(order)) and set(order)==set(G),'invalid order/graph');seen=set(); closure=set()
for n in order:
 rec=G[n];require(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*',n),'invalid module name');p=D/'src'/(n+'.lean');require(p.is_file() and sha(p)==rec['source'],n);im,bi=deps(p);require(im==rec['imports'] and bi==rec['builtin'] and set(im)<=seen,(n,'imports, order, or external dependency mismatch'));seen.add(n)
def visit(n):
 if n in closure:return
 closure.add(n)
 for k in G[n]['imports']:visit(k)
visit(F['root']);require(closure==seen,'extraneous or missing modules');require(set(p.stem for p in (D/'src').glob('*.lean'))==closure,'unlisted source input')
lean=args.lean.resolve();require(lean.name=='lean' and lean.exists(),'Lean executable missing');sysroot=lean.parent.parent
require(inventory(sysroot)==T,'Lean compiler/standard-library distribution mismatch; no proof run started')
env={'PATH':str(lean.parent)+':/usr/bin:/bin','LC_ALL':'C','TZ':'UTC','HOME':str(D)};vers=subprocess.check_output([str(lean),'--version'],env=env,text=True).strip();require(vers==F['version'],vers)
print(f"Validated source-only closure: {len(G)} modules, compiler {vers}",flush=True)
if args.check_only:sys.exit(0)
require(sys.platform=='linux' and args.output is not None,'Linux and --output /new/path required');out=args.output.resolve();require(not out.exists() and out!=D and D not in out.parents,'Refusing nonempty/existing output or an output inside source kit')
def avail():
 return int(re.search(r'^MemAvailable:\s*(\d+)',Path('/proc/meminfo').read_text(),re.M)[1])*1024
require(shutil.disk_usage(out.parent).free>=8*1024**3,'Need 8 GiB free disk initially; source kit untouched');require(avail()>=8*1024**3,'Need at least 8 GiB available memory before starting; source kit untouched')
out.mkdir();oo=out/'obj';lg=out/'logs';home=out/'home'
for p in (oo,lg,home):p.mkdir()
env['LEAN_PATH']=str(oo);env['HOME']=str(home)
# Source hashes, flags, output hashes, import identities and process exit are recorded on each fresh successful compilation. No --resume mode: a new cold run starts clean.
ob={};ban=re.compile(rb'sorryAx|Lean\.trustCompiler|Lean\.ofReduceBool|warning:|error:');ledger=out/'ledger.jsonl';tstart=time.monotonic()
try:
 for i,n in enumerate(order,1):
  p=D/'src'/(n+'.lean');rec=G[n];cap=rec['memory_mib'];require(isinstance(cap,int) and 100<=cap<=4400,'invalid memory cap')
  floor=max(5*1024**3,(cap+4352)*1024**2 if cap>1450 else 5*1024**3)
  require(avail()>=floor,(n,'memory admission failed; no new module accepted'));require(shutil.disk_usage(out).free>=1024**3,(n,'disk admission failed; no new module accepted'))
  obj=oo/(n+'.olean');tmp=oo/(n+'.olean.partial');log=lg/(n+'.log');flags=['-j1','-M'+str(cap),'--trust=0','-DwarningAsError=true']
  cmd=[str(lean),*flags,'-o',str(tmp),p.name]
  with log.open('wb') as handle:
   with subprocess.Popen(cmd,cwd=p.parent,env=env,stdout=handle,stderr=subprocess.STDOUT,start_new_session=True) as proc:
    cancelled=None
    try:
     while True:
      try:rc=proc.wait(timeout=1);break
      except subprocess.TimeoutExpired:pass
      if avail()<1536*1024**2 or shutil.disk_usage(out).free<512*1024**2:
       cancelled='emergency memory/disk floor';os.killpg(proc.pid,signal.SIGTERM)
       try:rc=proc.wait(timeout=6)
       except subprocess.TimeoutExpired:os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait()
       break
    except BaseException:
     if proc.poll() is None:os.killpg(proc.pid,signal.SIGTERM)
     raise
  txt=log.read_bytes();require(rc==0 and not cancelled and tmp.is_file() and not ban.search(txt),f'{n}: rejected, rc={rc}, guard={cancelled}; see {log}. This run is NOT a pass.')
  tmp.rename(obj);ob[n]=sha(obj)
  with ledger.open('a') as dst:print(json.dumps({'module':n,'source':rec['source'],'parents':{k:ob[k] for k in rec['imports']},'flags':flags,'object':ob[n],'log':sha(log),'exit':rc}),file=dst)
  if i%100==0 or n==F['root']:print(f'{i}/{len(order)} {n}',flush=True)
 text=(lg/(F['root']+'.log')).read_text()
 groups=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text);require(len(groups)==1 and groups[0][0]==F['name'] and set(y.strip() for y in groups[0][1].split(','))=={'propext','Classical.choice','Quot.sound'},'unexpected final axiom report; not a pass')
 (out/'PASS.json').write_text(json.dumps({'root':F['root'],'theorem':F['name'],'modules':len(G),'compiler':vers,'toolchain_manifest':sha(D/'TOOLCHAIN.json'),'source_manifest':sha(M),'elapsed_seconds':time.monotonic()-tstart,'ledger':sha(ledger),'literal_audit':text},indent=2))
 print('PASS: independently cold-compiled every listed module and the literal theorem/axiom probe. This is not a novelty check.')
except BaseException as e:
 (out/'NOT-COMPLETE.txt').write_text(str(e)+'\nPartial results cannot establish the final claim.\n');raise
