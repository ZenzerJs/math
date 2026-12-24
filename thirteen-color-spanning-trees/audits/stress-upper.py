from itertools import combinations
B=[{1,4,6,10},{0,4,5,9},{3,4,8,12},{2,4,7,11},{0,1,2,3},{1,9,11,12},{0,8,10,11},{3,7,9,10},{2,6,8,9},{1,5,7,8},{0,6,7,12},{3,5,6,11},{2,5,10,12}]
assert all(a&b for a,b in combinations(B,2))
assert [sum(c in a for a in B) for c in range(13)]==[4]*13
X={0,1,3,4,5,6};Y={2,7,8,9,10,11}
assert not X&Y and all(a&X and a&Y for a in B)
E=[1,6,10,0,5,9]
def expected(n):
 h,s=divmod(n,13)
 return 1 if n==2 else 4*h+sum(s>=x for x in (1,3,6,10))-1
def labels(n):
 h,s=divmod(n,13)
 if s==0:return B*h,None
 if s<=2:return (B*h+[X,Y])[:n],(13*h,13*h+1)
 if s<=5:return (B*(h-1)+[b for i,b in enumerate(B) if i!=4]+[B[i] for i in E])[:n],None
 if s<=9:return (B*h+[B[i] for i in E+[3,8,12]])[:n],None
 return (B*(h+1))[:n],None
def witness(n):
 if n<=5:return {p:c for c,p in enumerate(combinations(range(n),2))}
 if n<=9:
  V=[divmod(i,3) for i in range(n)]
  return {(i,j): (9+V[i][0] if V[i][0]==V[j][0] else (m:=((V[j][1]-V[i][1])*pow((V[j][0]-V[i][0])%3,-1,3))%3)*3+(V[i][1]-m*V[i][0])%3) for i,j in combinations(range(n),2)}
 if n<=13:L=B[:n];special=None
 else:L,special=labels(n)
 assert len(L)==n
 return {(i,j):(12 if (i,j)==special else min(L[i]&L[j])) for i,j in combinations(range(n),2)}
def rank(n,edges):
 p=list(range(n))
 def find(x):
  while p[x]!=x:x=p[x]
  return x
 r=0
 for a,b in edges:
  a,b=find(a),find(b)
  if a!=b:p[a]=b;r+=1
 return r
for n in range(2,261):
 c=witness(n)
 assert len(c)==n*(n-1)//2 and all(0<=i<13 for i in c.values())
 ranks=[rank(n,[e for e,i in c.items() if i==j]) for j in range(13)]
 assert max(ranks)==expected(n),(n,ranks,expected(n))
print('PASS: explicit symmetric simple graph colorings n=2..260 have exact claimed maximum of colour-layer forest ranks')
