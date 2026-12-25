# Lean scope

The main theorems of the paper (Theorems 1, 2, 4 and 5) are **not** proved in Lean; only the finite algebraic parts listed below are. Run `sh check.sh` with Lean 4.19.0 and Std. The proofs work with exact integers, with positive common denominators where indicated. No floating-point estimates or native proof evaluation are used.

| Paper claim | Scope | Lean declaration |
|---|---|---|
| Radial displacement and local cone equations imply the tridiagonal system | PROVED | `Motion.differences`, `Motion.ray_system`, `Motion.ray_example`. These use integer vertex coordinates in common units and coefficients with any common positive denominator D. |
| Tridiagonal step of the straightening lemma | PROVED | `Motion.inverse`, `Motion.straighten`, `Motion.columns` for arbitrary finite lengths and nonnegative rational coefficients with any positive integer denominator |
| Theorem 1, simultaneous cost transfer | PROVED in part | `Motion.simultaneous` recovers prescribed relative increments and preserves both displacements while bounding all sublinear costs with the stated ordered additive laws, given the integer tridiagonal equations. `Motion.polygonal` starts directly from the two local vertex equations. |
| Theorem 1, geometry and limit | NOT covered | No derivation of the cone coefficients from convexity, polar-angle lifting, real integration, compactness or passage to arcs |
| Theorem 2, Makespan | PROVED in part | `Motion.pointwise` gives the projected dual bound and necessary equality conditions for strict interior parameters in scaled integral coordinates, so only where √(1−(p·ν)²) is rational. No optimization over routes or proof of the stationarity equations. |
| Proposition 3 on all optimal motions | NOT covered | No trajectory classification |
| Theorem 4, MinMax | PROVED in part | `Motion.lens` proves weak duality for a single pair of velocity vectors. `Motion.balance` proves equal lengths at tight interior weights. No minimax interchange, global attainment or bound on arc pieces. |
| Theorem 5, FlowTime | PROVED in part | `Motion.budget`, `Motion.optimal_cut`, `Motion.optimal_splice`, `Motion.attainment` prove both implications, equalities at an optimum and equivalence of attainment under explicit cut and concatenation bounds. No proof of the geometric hypotheses or existence by compactness. |
| Proposition 7 and numerical table | NOT covered | No Lipschitz constant, quadrature or numerical optimality certificate |
| Error of joining swap samples by straight lines | PROVED for one example | `Motion.Swap.cuts_disc` verifies strict overlap at the midpoint of the first sample interval of the first published program version, using supplied binary fractions. It shows why samples must not be joined by straight lines. The present program evaluates the arc between its samples. This is not modelled in Lean. |
| Error in the polygon routes of the first program version | PROVED for one example | `Motion.Square.missing` shows a blocked square example where both endpoints disappear from the hull in the integer version of the program's stack rule. The present program puts them back into their edges afterwards. This step and the Python runtime are not modelled. |

## Reading the formulas

In `Rays`, the numbers radial, left and right are numerators with a common denominator D. Multiplying the radial and cone factors gives s = D² for the matrix step. A list of m−1 links describes m edges. `(a,b)` stands for the two coefficients a/s and b/s of one internal vertex. `System s 1 s l e (times s d)` is the paper's equation after clearing s. `Seq` is an index function, and only the first m values matter. `Positive` constructs rows from projections by addition and multiplication by nonnegative integers. `Inverse` proves weighted column sums and recovery for every right-hand side coming from the system. At the initial parameters these give a column-stochastic matrix after division by K.

For a move, the first Boolean selects the robot (true for A), the second selects the coordinate. `transfer` returns numerators v with common denominator K. The input and prescribed displacements can already be in any common integer units. The first proof `transfer` uses integer-valued costs. The more general `simultaneous` allows any target satisfying `Measure`, including nondiscrete costs. Its `Gauge` hypothesis only requires subadditivity and homogeneity for nonnegative integer multipliers. `gauge_example` checks the integer instance. No real Euclidean norm is constructed in Lean. `tent_system`, `taxi_law` and `tent_lift` exercise a nonstraight two-edge example.

In `Frame`, α and β are midpoint components, r is half the relative speed, and the dual projections are c/k and d/k. `velocity_example` uses (±4,3) with common speed 5. In `lens` the velocity difference r is the full relative speed. `lens_example` instantiates both lens constraints. In `Cuts`, the intermediate configuration includes the arrival order. The prefix and suffix lower bounds and availability of splices are assumptions. `flow_example` instantiates these with two different choices. The three mutation tests change a first diagonal coefficient, reduce a tight speed bound and reduce a minimum flow cost, each by one.

Code follows the package MIT licence. Text follows CC BY 4.0, dIHlHIb, 2026.
