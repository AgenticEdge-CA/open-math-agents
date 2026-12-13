"""Exact centroid and instability transition under independent y,z stretches."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
import json

half = [
    (-14000, 0, 0),
    (-8381, -7513, 181),
    (-3929, -9999, 324),
    (442, -10502, 454),
    (4312, -9402, 589),
    (7191, -7168, 630),
    (8888, -4255, 737),
    (8871, 0, 661),
]
V = half + [(x,-y,z) for x,y,z in half[6:0:-1]]
I = range(14)


def sub(a,b):
    return tuple(u-v for u,v in zip(a,b))


def dot(a,b):
    return sum(u*v for u,v in zip(a,b))


def cross(a,b):
    x,y,z = a
    u,v,w = b
    return (y*w-z*v,z*u-x*w,x*v-y*u)


def normal(i,j,k):
    return cross(sub(V[j],V[i]),sub(V[k],V[i]))


assert len(set(V)) == 14
C = tuple(sum(p[h] for p in V) for h in range(3))  # 14 times an interior point
facets = {}
for i,j,k in combinations(I,3):
    n = normal(i,j,k)
    if not any(n):
        continue
    val = [dot(n,sub(v,V[i])) for v in V]
    if min(val) < 0 < max(val):
        continue
    assert any(val)
    if max(val) > 0:
        n = tuple(-x for x in n)
    face = tuple(t for t in I if not val[t])
    facets[face] = n
assert len(facets) == 23
for i in I:
    normals = [n for face,n in facets.items() if i in face]
    assert any(dot(cross(a,b),c) for a,b,c in combinations(normals,3))

# Walk each supporting polygon in positive boundary order and fan from vertex 0
# of that polygon. Every vertex has already been certified extreme.
edges = {}
mass = 0
moment = [0,0,0]
for face,n in facets.items():
    for tail in permutations(face[1:]):
        loop = (face[0],)+tail
        sides = list(zip(loop,loop[1:]+loop[:1]))
        if all(dot(n,normal(a,b,c))>0 for a,b in sides for c in face if c not in (a,b)):
            break
    else:
        raise AssertionError("cyclic order")
    for a,b in sides:
        edges[a,b] = edges.get((a,b),0)+1
    for j,k in zip(loop[1:],loop[2:]):
        a,b,c = [sub(tuple(14*x for x in V[t]),C) for t in (loop[0],j,k)]
        m = dot(a,cross(b,c))
        assert m>0
        mass += m
        for h in range(3):
            moment[h] += m*(4*C[h]+a[h]+b[h]+c[h])
assert all(edges[a,b] == edges[b,a] == 1 for a,b in edges)
assert len(V)-len(edges)//2+len(facets) == 2
G = tuple(F(x,56*mass) for x in moment)
assert G[1]==0


def coeff(i,j):
    return tuple(x*y for x,y in zip(sub(V[j],V[i]),sub(V[i],G)))


def D(i,j,s,t):
    a,b,c = coeff(i,j)
    return a+s*b+t*c


# s and t are squared stretches. All tests are affine on this strip.
def transition(s):
    a,b,c = coeff(6,5)
    assert c<0
    return -(a+b*s)/c


for s in (F(9999,10000), F(10001,10000)):
    T = transition(s)
    assert 4<T<7
    for j in I:
        if j!=0:
            assert D(0,j,s,0)<0 and coeff(0,j)[2]<=0
    for i in range(1,8):
        assert (i,i-1) in edges
        assert D(i,i-1,s,0)>0
        if i!=6:
            assert D(i,i-1,s,T)>0
    assert D(6,5,s,T)==0
    for j in I:
        if j not in (5,6):
            assert D(6,j,s,T)<0 and coeff(6,j)[2]<=0
# Explicit rational coordinates at unit stretches. Verify on the actual edge set.
assert [i for i in I if all(D(i,j,1,1)<0 for j in I if (i,j) in edges)] == [0]
print("Centroid", *G)
print("Squared z stretch threshold at unit y",transition(F(1)))
print(json.dumps({"interval":["7","14"]}))
