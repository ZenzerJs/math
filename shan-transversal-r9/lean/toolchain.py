from pathlib import Path
import hashlib,sys,json,re
def sha(p):
 with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def inventory(root):
 root=Path(root);q=[root/'bin/lean']+[f for f in (root/'lib').rglob('*') if f.is_file() and (f.name.endswith(('.so','.olean','.olean.private','.olean.server','.ir','.ir.sig')) or '.so.' in f.name)]
 return {str(f.relative_to(root)):sha(f) for f in sorted(q)}
if __name__=='__main__':
 t=inventory(sys.argv[1]);p=Path(sys.argv[2]);p.write_text(json.dumps(t,sort_keys=True));print('Pinned',len(t),'Lean distribution files, manifest',sha(p))
