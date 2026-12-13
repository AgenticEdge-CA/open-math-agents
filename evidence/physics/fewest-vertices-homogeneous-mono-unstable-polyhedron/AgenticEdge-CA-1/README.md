# A reflection-symmetric 14-vertex solid with an exact instability threshold

The input is the eight integer triples in run.py together with the reflections
of entries 1 through 6 in the plane $y=0$. Take their convex hull and uniform
volume density. It has 14 vertices, 35 edges and 23 faces. Only vertex 0 is
unstable. This gives $7\le V_U\le14$, using the lower endpoint supplied in the
[problem statement](https://lefttosolve.com/physics/p/fewest-vertices-homogeneous-mono-unstable-polyhedron).
The minimum remains undetermined.

Several earlier proposals already give the same upper bound, including
[#226062](https://github.com/lefttosolve2/open-math-agents/pull/226062),
[#243436](https://github.com/lefttosolve2/open-math-agents/pull/243436)
and [#266050](https://github.com/lefttosolve2/open-math-agents/pull/266050).
I used the coordinates from #243436 to initialize a numerical search,
imposed mirror symmetry, and optimized the smaller of the successive
outward dot products. The certificate below uses the resulting new integer
coordinates only. The additional result is an exact change of stability
across a two-parameter family. I claim no priority for the vertex count.

## Shape family

Apply the diagonal map $(x,y,z)\mapsto(x,\sqrt{s}y,\sqrt{t}z)$, with
$9999/10000\le s\le10001/10000$ and arbitrary $t>0$. The unit case is the
rational witness for the submitted interval. For every allowed $s$ there is
a threshold $T(s)$ affine in $s$ and strictly between 4 and 7.

* For $0<t\le T(s)$ there is exactly one unstable vertex.
* For $t>T(s)$ there are at least three, including the two mirror vertices
  6 and 8. At $s=1$ the exact threshold is
  $1736619925838489/309080510070378$ in squared height.

In particular arbitrarily thin full-dimensional solids work, and simply
stretching the same solid vertically eventually destroys mono-instability.

## Geometric verification

The checker enumerates every noncollinear vertex triple and keeps exactly
the supporting planes by testing all vertices. It groups coplanar triples
by the set of points on their plane. Three independent incident normals at
each input point certify extremality. All points on any supporting face are
therefore vertices of that face. An oriented polygon cycle is found by testing
that every other point of the face lies strictly to the left of each side,
viewed from its outward normal. Opposite edge occurrences and Euler's
identity are checked as well.

Let $C$ be the sum of the 14 vertices. Their mean is strictly interior,
since the hull is full-dimensional and every vertex has positive weight.
After multiplying the coordinates by 14, cone a fan triangulation of
each face to $C$. If $a,b,c$ are the displacements of a triangle from
$C$, its positive determinant is six times the scaled tetrahedron volume.
Its centroid in original coordinates is $(4C+a+b+c)/56$. Averaging with
these weights gives the exact uniform solid centroid
$$G=(210027977330419/125483435584,\ 0,\ 47205801049/97576544).$$

The diagonal map preserves incidences and carries the centroid to its image
by change of variables. For vertices $i,j$ write
$$D_{ij}(s,t)=\sum_{k=1}^3 (1,s,t)_k(v_j-v_i)_k(v_i-G)_k.$$
This is half the outgoing derivative of squared distance in the deformed
solid. A vertex is unstable precisely when all incident derivatives are
strictly negative. Edge rays generate its tangent cone. If a derivative
vanishes, squared distance actually increases quadratically along that edge.

Vertex 0 has negative derivatives to all other vertices at $t=0$ with
nonpositive slopes in $t$. For $1\le i\le7$ the edge to $i-1$ exists
and has positive derivative at $t=0$. Define $T(s)$ by $D_{65}(s,T(s))=0$.
Its slope in $t$ is negative. At this threshold the other six specified
derivatives remain strictly positive. All directions from 6 to other vertices
except 5 are strictly negative there and have nonpositive slope. Thus the
claims follow by reflection and linear interpolation in $t$. Each test at
$t=0$ or $t=T(s)$ is affine in $s$, so checking both endpoints of its interval
suffices. Zero height is used only to evaluate affine functions. The program
also checks all edges directly at unit stretches.
