import itertools
def canon(p,k):
    k%=p; return min(k,p-k)
occ=set()
for p in range(3,402,2):
    m=(p-1)//2
    for A,B in itertools.combinations(range(1,m+1),2):
        quad={A,B,canon(p,A+B),canon(p,A-B)}
        if len(quad)<4: continue
        if all(any((e1*a+e2*b+c)%p==0 for e1 in (1,-1) for e2 in (1,-1)) for a,b,c in itertools.combinations(sorted(quad),3)):
            occ.add(p)
print(sorted(occ)[:20], all(p%3==0 for p in occ), len(occ))
