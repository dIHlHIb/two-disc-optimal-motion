# PARTIAL Lean verification

dIHlHIb

Theorems 1, 2, 4 and 5 are **partly proved**. The geometric calculations use exact integers, with positive common denominators where indicated. The trajectory argument uses an abstract clock and reachability relation. The unrestricted continuous results and the numerical values remain outside Lean.

The theorem names below are in `Motion`. Each PROVED row concerns the stated model and assumptions only.

| Claim | Theorem | Status |
|---|---|---|
| Radial displacement and local cone equations with matching endpoints imply the tridiagonal system for the sample increments. | `differences`, `ray_system`, `ray_example` | PROVED |
| Tridiagonal straightening for any finite list of nonnegative rational coefficient pairs with a positive common denominator. | `inverse`, `straighten`, `columns` | PROVED |
| Lemma 6 for a supported chain with strict turns, a viewpoint on the open chord and separated samples on corresponding rays, in common integer units. | `outward`, `coefficients`, `polygonTurn`, `links`, [`Motion.polygonMatrix`](lean/Reduction.lean) | PROVED |
| Lemma 6 for arbitrary real coordinates and any viewpoint in the polygon. | `polygonMatrix` covers the restricted case above | PARTLY PROVED |
| Simultaneous transfer under the integer systems or the two local vertex equations, with cost laws as below. | `transfer`, `costBound`, `simultaneous`, `polygonal` | PROVED |
| Finite blocks following the ray samples, and single-block transfer for a prescribed chord including coincident endpoints. | `groupBound`, `reduction`, `clearChord` | PROVED |
| Choice between two given routes for traced paths with exterior vertices and all required line crossings already sampled. | `passage`, `ordered`, `polyline` | PROVED |
| Given the two routes, positive wall constants, horizontal endpoints on opposite sides and a common exterior half-plane per input edge, paired moves tracing the input path admit one simultaneous lift. | [`Motion.finiteReduction`](lean/Finite.lean), `meshExterior`, `splitMesh`, `unmesh` | PROVED |
| Theorem 1 for all collision-free motions of translating convex bodies. | `finiteReduction` covers the finite case above | PARTLY PROVED |
| Construction of the routes from the bodies, polar-angle lifting for continuous paths, real integration, compactness and passage from polygons to arcs. | — | NOT covered |
| Theorem 2 projected inequality under `Projected`, including the equality criterion for strictly interior dual parameters. | `pointwise` for `Frame`, [`Motion.exactPointwise`](lean/Pointwise.lean) without a rational root assumption | PROVED |
| Fixed finite legs with nonnegative half-lengths and `Disk` data. Weak duality, then equality, optimality and schedule uniqueness given `Stationarity`. | `makespanBound`, `Stationarity.run`, [`Motion.optimum`](lean/Optimum.lean) | PROVED |
| Theorem 2, continuous Makespan. No general existence of stationary parameters, uniqueness of the dual point, unrestricted maximization or disc boundary dichotomy. | `exactPointwise`, `optimum` | PARTLY PROVED |
| Proposition 3, classification of all optimal motions. | — | NOT covered |
| Finite MinMax bound for `Lengths` and `Lenses`. With tightness at an interior weight, optimality, equal totals and the two direction and rest tests. | `lens`, `balance`, `lengthsBound`, `tightDirection`, [`Motion.minMax`](lean/MinMax.lean) | PROVED |
| Theorem 4, continuous MinMax. No minimax interchange, global attainment or nine-part bound for disc motions. | `lengthsBound`, `minMax` | PARTLY PROVED |
| FlowTime thresholds, optimal cuts and splices, and equivalence of attainment under `ClockLaws` and `Cuts`. | `budget`, `optimal_cut`, `optimal_splice`, `attainment` | PROVED |
| The same conclusions for deadline certificates given `Timeline`, `Space` and `Distances`. | `restrict`, `remaining`, `concatenate`, [`Motion.flowThreshold`, `Motion.flowPaths`](lean/FlowPaths.lean) | PROVED |
| Theorem 5 for the planar robots. No construction of geometric distances or proof of continuous attainment by compactness. | `flowThreshold`, `flowPaths` | PARTLY PROVED |
| Proposition 7 and the numerical table, including the Lipschitz estimate, quadrature and numerical optimality. | — | NOT covered |
| For the supplied binary fractions from the first swap example, straight interpolation gives strict overlap at the first interval's midpoint. | `Motion.Swap.cuts_disc` | PROVED |
| In one blocked square example the integer hull stack rule drops both endpoints. | `Motion.Square.missing` | PROVED |
| Current program's arc evaluation, restoration of endpoints to hull edges and Python runtime. | — | NOT covered |

## Reading the formulas

In `Rays`, the numbers radial, left and right are nonnegative numerators with a common denominator D > 0 for the transfer. Multiplying the radial and cone factors gives s = D² for the matrix step. A list of m−1 links describes m edges. `(a,b)` stands for the two coefficients a/s and b/s of one internal vertex. `System s 1 s l e (times s d)` is the paper's equation after clearing s. `Seq` is an index function, and only the first m values matter. `Positive` constructs rows from projections by addition and multiplication by nonnegative integers. `Inverse` proves weighted column sums and recovery for every right-hand side coming from the system. At the initial parameters these give a column-stochastic matrix after division by K.

For a move, the first Boolean selects the robot (true for A), the second selects the coordinate. `transfer` returns numerators v with common denominator K. The input and prescribed displacements can already be in any common integer units. `transfer` uses integer-valued costs. The more general `simultaneous` allows any target satisfying `Measure`, including nondiscrete costs. Its `Gauge` hypothesis only requires subadditivity and homogeneity for nonnegative integer multipliers. `gauge_example` checks the integer instance. No real Euclidean norm is constructed in Lean. `tent_system`, `taxi_law` and `tent_lift` exercise a nonstraight two-edge example.

## Polygon geometry and finite crossings

The paper describes a check on 200 random chains, and Lean now proves the matrix conclusion for every chain satisfying `Polygon` and `Samples` in the model above. Here n counts internal vertices. `Polygon` places the viewpoint on the chord by positive weights, requires strict turns in one orientation and tests all vertices against each supporting edge. `Samples` requires matching endpoints. At each internal vertex v the sample x lies on the same ray from o by a positive ratio, and some linear test has p·o < d, p·v ≤ d ≤ p·x. This permits x = v. These hypotheses give the outward order and nonnegative cone coefficients with a common denominator. `polygonMatrix` gives nonnegative columns of sum K and recovers K times each chain edge from the sample increments.

`reduction` takes one finite block of paired moves per sample interval. Their relative totals must match its increments. The total cost bound uses **all** moves, including pauses. `clearChord` only needs that matching condition for one block. It proves the transfer, leaving the safety of the prescribed chord to the caller. `geometryExample` and `reductionExample` use a trapezoid, two radial factors and a shared translation in each block. `clearExample` checks one block.

For [`finiteReduction`](lean/Finite.lean) the viewpoint is the origin and the relative endpoints lie on the negative and positive horizontal rays, respectively. A wall (p,d) has d > 0. The forbidden region satisfies p·x < d for every wall. `SafeEdges` requires a wall with p·x ≥ d at **both** ends of each edge. `Traces` identifies the relative increments of the supplied paired moves with the input edges. Each [`Route`](lean/Routes.lean) is a supported polygonal chain with those endpoints and safe edges. Its internal vertices satisfy all p·v ≤ d, lie strictly on the designated side of the chord and have strictly ordered rays.

The proof selects a side and finds the ordered ray samples, even for an input that doubles back. `commonMultiple` and `chooseMesh` give a positive subdivision factor divisible by the nonzero changes in the axis and ray-line tests. After scaling, each move becomes that many copies. `slope`, `refined`, `splitMesh` and `meshAcross` rule out skipping a zero at a strict crossing. `meshExterior` preserves exterior samples. `polyline` then applies. `partitionCost`, `telescope`, `regroup`, `repeatCost` and `unmesh` account for the entire original path, including steps outside the chosen crossing.

The conclusion `Lifted` gives a safe route with a single denominator K > 0 and a single sequence w for all costs. The relative moves are K times that route's edges, both robots' totals are K times their input totals, and the sum of F on w is bounded by K times the input sum for every `Measure` and `Gauge` above. `routeDiamond` and `detourExample` use a diamond and a detour via (0,2). `unsplit` and `finiteExample` treat a crossing strictly inside an input edge.

## Makespan on fixed legs

In `Frame`, α and β are midpoint components, r is half the relative speed, and the dual projections are c/k and d/k. With r,J ≥ 0, k > 0, the speed bounds below, h²+d² = k² and −h ≤ c ≤ h, `pointwise` gives cα+dβ+hr ≤ kJ. For −h < c < h, equality implies α = 0 and hβ = dr. `velocity_example` uses (±4,3) with common speed 5.

For `Projected`, r,J ≥ 0, k > 0, c²+d² ≤ k² and both (α±r)²+β² ≤ J². Put z = kJ−cα−dβ. `exactPointwise` gives z ≥ 0 and z² ≥ (k²−d²)r². If c²+d² < k², equality in the square comparison holds exactly when α = 0, kβ = dJ and J² = r²+β². This covers zero r or J and requires no rational square root. `irrationalExample` has k²−d² = 3.

On a finite route, `Axes` gives tangent (a,b)/g and normal (−b,a)/g with g > 0. `Schedule` has nonnegative times J, both speed bounds and total midpoint displacement (X,Y)/g. Now r is the half relative displacement on each leg. `Disk` uses a dual vector (p,q)/k in the closed unit disk and nonnegative **integer** roots h with h²+D² = (kg)², where D = qa−pb. The bound is pX+qY+Σhr ≤ kg ΣJ.

`Stationarity` assumes an interior dual point, nonnegative r, the two endpoint equations for (0,β) and, on each leg, hβ = Dr and hJ = kgr. `optimum` gives equality and compares with all represented dual points, even with a different k, and all schedules on these data with integer α, β and J. Irrational competitors are not covered. Every equal-time schedule agrees in α, β and J on the listed legs. `stationaryExample` checks a two-leg turn of time nine. This uniqueness concerns the schedule on the fixed legs.

## MinMax on fixed legs

In `lens`, r is the full relative speed. `lens_example` instantiates both constraints. In `Lengths`, r ≥ 0 is the full relative displacement on a leg. The two local displacements are (x+r,y) and (x,y), with nonnegative length bounds A and B. The endpoint totals (X,Y)/g are those of robot B. `Lenses` uses a unit-disk dual point with local projection numerators (C,D) = (pa+qb,qa−pb). The vectors (w,z) and (C−w,D−z) have norms at most θ and kg−θ, respectively, with 0 ≤ θ ≤ kg.

`lengthsBound` gives pX+qY+Σwr ≤ kg max(ΣA,ΣB). `minMax` assumes equality for supplied primal and dual data and 0 < θ < kg. It compares with all competitors on the same legs whose displacements and length bounds are integers in the chosen units. Every minimizing assignment has ΣA = ΣB. Each displacement has zero determinant with its corresponding lens vector and must vanish if that vector is strictly inside its radius. `equalExample` checks a tight two-leg case.

## Trajectories and deadlines

In `Cuts`, the intermediate configuration includes the arrival order. The prefix and suffix lower bounds and availability of splices are assumptions. `flow_example` instantiates these with two different choices.

`Timeline` adds a nonnegative total order, zero and elapsed times to the ordered clock laws. `Space` supplies safety and a reachability relation closed under addition of consecutive durations. `Travel` requires the given endpoints, safety at every time and reachability on every subinterval. Restriction and concatenation give the cut and splice comparisons. `Deadlines` specifies a robot that stays at goal from time a through a+b, with both at goal by a+b. Deadlines can have slack, and either robot can be first. A `Meeting` must admit a joint prefix and a solo suffix with that robot fixed. `Distances` assumes **attained** shortest times M and d for both parts of every feasible meeting.

`flowThreshold` equates feasibility of a+(a+b) ≤ t and M+(M+d) ≤ t for any threshold t. `flowPaths` equates existence of minimizers. Every minimizing deadline certificate gives a minimizing meeting with a = M and b = d. Every minimizing meeting gives a minimizing certificate of equal cost. This does not assert that a minimizing meeting exists. `flowPathExample` uses a nonconstant discrete path with deadlines 0 and 1.

## Rebuilding and trust

Run `sh check.sh` with Python 3 and Lean 4.19.0 (core and Std). Use `lean` on PATH or set `LEAN` to the executable. The script checks the version and builds every module in a fresh temporary directory with the package's [toolchain pin](lean-toolchain), including under elan. It rejects proof holes and added axioms, compares the complete reports byte for byte with [AXIOMS.txt](lean/AXIOMS.txt) and removes the directory. The only permitted dependencies are `propext`, `Classical.choice` and `Quot.sound`. No proof uses native evaluation. The three mutation tests change a first diagonal coefficient, reduce a tight speed bound and reduce a minimum flow cost, each by one.

Code follows the package MIT licence. Text follows CC BY 4.0, dIHlHIb, 2026.

This work was written with heavy use of AI systems. No human expert or journal has reviewed this work.
