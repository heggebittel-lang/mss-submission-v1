from fractions import Fraction as F
from itertools import combinations,product,permutations
from collections import Counter

if not __debug__:
    raise SystemExit("Run without -O so that the test assertions are active.")
# Appendix E. J = 0. Even targets are required. Allow one additional
# good outside the focal list. The two factors include boundary equality.
cnt=Counter()
for m in range(3,9):
 ev=set(range(2,m+1,2))
 for head in [0,1]:
  src=[head,*range(3,m+1,2)]
  for targets in product(range(1,m+2),repeat=len(src)):
   if not ev.issubset(targets) or any(i==z for i,z in zip(src,targets)):continue
   groups={z:[i for i,q in zip(src,targets) if z==q] for z in set(targets)}
   for tau,factor in product([1,-1],[F(1),F(2)]):
    for H in [F(2),F(100),*[F(1+2*(i-1)) for i in range(3,m+1,2)]]:
     X={0:H,1:F(1),m+1:F(5)}
     h={1:F(1,100) if tau==1 else F(1)}
     for i in range(2,m+1):
      h[i]=F(1)
      X[i]=X[i-1]+2+tau*(-1)**(i-1)
     def slopes(A):
      s=[A[0],A[1]/h[1]]+[A[j]-A[j-1] for j in range(2,m+1)]
      return s,[s[j]-s[j-1] for j in range(1,m+1)]
     c={z:min(X[i] for i in g)/X[z]/factor**tau for z,g in groups.items()}
     B=X.copy()
     if head==0 and targets[0]==1:
      B[0]=X[2]/(1+h[1])
      B[1]=h[1]*B[0]
      cnt['loop']+=1
     else:
      for z in sorted(groups,key=lambda z:z not in ev and z!=m+1):
       g=sorted(groups[z],key=X.get)
       for i in g:
        if X[i]==X[g[0]]: B[i]=c[z]*B[z]
        elif tau==-1:B[i]=max(X[i],B[g[0]])+1
        if i==0:B[1]=h[1]*B[0]
        if i==1:B[0]=B[1]/h[1]
       if 0 in g and len(g)==2:cnt['tie' if X[g[0]]==X[g[1]] else 'first' if g[0]==0 else 'second']+=1
      assert all(tau*(B[j]-X[j])<=0 for j in range(1,m+1,2))
     d,e=slopes(X)[1],slopes(B)[1]
     t=min([F(1)]+[w/(w-v) for w,v in zip(d[1:],e[1:]) if w*v<=0])
     A={i:X[i]+t*(B[i]-X[i]) for i in X}
     s,d=slopes(A)
     assert min(s)>0 and tau*d[0]>=0
     for z,g in groups.items():
      assert tau*(min(A[i] for i in g)-c[z]*A[z])>=0
      for i,j in permutations(g,2):assert (A[i]<=A[j])==(X[i]<=X[j])
     if 0 not in d[1:]:assert d[0]==0 and all(min(A[i] for i in g)==c[z]*A[z] for z,g in groups.items())
     cnt['E']+=1
# Appendix F. All three possible placements of the two shared sources.
for a,b,c in combinations(range(1,10),3):
 for u,v in combinations([a,b,c],2):
  for R in [F(5,4),F(2),F(10)]:
   def P(x):return F(x,u) if x<=u else 1+(R-1)*(x-u)/(v-u)
   S=[F(1,u)]+[(P(y)-P(x))/(y-x) for x,y in zip([0,a,b],[a,b,c])]
   assert P(v)==R*P(u) and min(S)>0 and sum(x!=y for x,y in zip(S,S[1:]))<=1
   cnt['F']+=1
print(cnt)
n=0
for g in map(F,['0','1/10','1/2','2/3','1']):
 for A,q,p,v in product(range(1,7),repeat=4):
  if q<=g*A:continue
  l=g or min(F(1),F(q,2*A))
  r=(1/l+max(F(A,q),(1-F(v,q))/l))/2
  z=1+F(p,q)+(1-l)*r
  def W(i,j,k):return i*r+j+k*z-i*k*(1-l)*r
  x=[W(1,0,0),W(1,1,0),W(1,0,1),W(0,1,1)]
  assert [u-w for u,w in zip(x,[0]+x)]==[r,1,F(p,q),1-l*r]
  assert z>r and r/A>F(1,q)>(1-l*r)/v>0 and z-(1-l)*r>=g*z and l*r>=g*r
  n+=1
print('substitution checks',n)
n=0
for a,b,c in combinations(range(10),3):
 for R in [F(1,1000),F(1000)]:
  Z=[sum(R**k for k in range(i)) for i in range(10)]
  for u,v in product([F(1,3),F(1),F(9)],repeat=2):
   assert ((Z[c]-Z[b])/v>(Z[b]-Z[a])/u)==(R>1)
   if a>0:
    y=[F(5)+F(3)*Z[i-1] for i in range(1,11)]
    assert y[:2]==[5,8] and ((y[c]-y[b])/v>(y[b]-y[a])/u)==(R>1)
   n+=1
print('geometric spacing checks',n)

# Figure 1 and the binding constraint in Figure 2.
h=[0,2,6,8,10]
t=[0,2,3,4,6]
assert [F(h[i]-h[i-1],t[i]-t[i-1]) for i in range(1,5)]==[1,4,2,1]
def tolerance(g):
    return min((2*g-1)/(2+g),F(1,4))
assert [tolerance(g) for g in map(F,['1/2','3/4','6/7','1'])]==[0,F(2,11),F(1,4),F(1,4)]
print('Figure checks passed.')
