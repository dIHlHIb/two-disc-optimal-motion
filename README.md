**PARTIAL Lean verification.** The continuous results below are claims of the paper. [STATUS.md](STATUS.md) lists the finite and conditional results checked in Lean.

# Optimal motion of two disc robots: MinMax, Makespan, FlowTime

Two unit discs move in the empty plane from start to goal positions without overlapping. Which joint motion is best? For the total path length (MinSum) this was solved by Kirkpatrick and Liu ([arXiv:1607.04005](https://arxiv.org/abs/1607.04005)). Abrahamsen and Halperin ask the same for three other measures (*Ten Problems in Geobotics*, Problem 2DiscsNoObstacles, [arXiv:2408.12657](https://arxiv.org/abs/2408.12657)):

- **MinMax**: the longer of the two paths
- **Makespan**: the time until both have arrived, with speeds at most one
- **FlowTime**: the sum of the two arrival times

**Status in short:** Makespan is answered, MinMax in part, and FlowTime is only reduced to a search over one point of the plane. See [Limits](#limits).

The paper is [paper/paper.pdf](paper/paper.pdf).

![Optimal Makespan motion of the crossing example](paper/figure.svg)

## Results

1. **Reduction.** Every collision-free motion can be replaced by one whose relative position runs monotonically along one of at most two explicit convex curves (for discs: tangent, arc, tangent). The replacement increases neither path length nor the elapsed time, all at once. This holds for any two translating convex bodies.
2. **Makespan.** On each curve the optimum is the maximum of a concave function of two variables. Either one disc goes straight and determines the time, or both discs always move at full speed with explicit velocities that depend on two real parameters.
3. **MinMax.** On each curve the optimum is the maximum of a concave function of three variables. Either it equals the longest displacement, or both paths have the same length and can be chosen to consist of finitely many segments and arcs.
4. **FlowTime.** The optimum is a Makespan motion followed by a shortest path of one robot. What remains is a minimization over one point of the plane, for which we give no closed description.

## Earlier work on Makespan

- Two discs that stay in contact move like the two ends of a rod. Time-optimal motions of a rod whose points have bounded speed were given by Chen and Ierardi ([Algorithmica 18, 1997](https://doi.org/10.1007/BF02526032)) and, for two robots carrying a ladder, by Chen, Suzuki and Yamashita ([IEEE Trans. Robotics and Automation 13, 1997](https://doi.org/10.1109/70.631233)). So the contact part of our Makespan motions is not a new type of motion. We could read only the abstracts of these papers.
- Demaine, Fekete, Keldenich, Meijer and Scheffer ([arXiv:1801.01689](https://arxiv.org/abs/1801.01689), Figure 20) study one instance: a disc moves by 4 past a disc that starts and ends midway. They give a motion with makespan 4.16... and state that they have no proof of optimality. Our formula gives 4.15666.
- The question is also in the [WAFR 2026 open problems list](https://algorithmic-robotics.org/open_problems/WAFR_2026_Open_Problems.pdf). It reports, as a personal communication of Jack Stade, that the optimal motion in that instance contains no circular arc. Our formula agrees with this.

## Limits

- "Characterize" can be read in different ways. We consider Makespan characterized, except that when one disc runs straight and determines the time, we do not characterize all motions of the other disc. We consider MinMax characterized up to the breakpoints that come from a maximizer, and FlowTime only reduced to a problem in two real variables.
- No obstacles, no rotations, no acceleration bounds, two robots only.
- The shape results (second half of 2 and 3) are proved for discs.
- The numerical checks use floating point. The FlowTime values come from a local search and are not certified.
- Apart from the contact case named above we found no earlier solution, which does not prove that there is none.

## Reproduce

Python 3.8 or later, no packages:

```
python3 run_all.py
```

This checks the central lemma in exact arithmetic, evaluates the formulas on 20 instances, and compares them with a separate program that searches the four-dimensional configuration space directly and shares no code with the formulas. The search checks every final straight step against the original endpoints and body. Reported costs round step lengths upward. A failed final search returns infinity and an empty path. The run fails if its value is more than 10⁻⁶ below our numerical value of the formula. For FlowTime that value comes from a local search itself, so such a failure can also mean that this search missed the minimum. It takes a few minutes at most on one core. `python3 run_all.py --full` uses the extra refinement level used in the paper. The refreshed `data/results.json` records a full run with Python 3.11 on macOS arm64. Numerical search results can vary between environments, including the excesses in the paper's table. The original table data are in the same file at revision `8744c2d`.

| File | Content |
|---|---|
| `src/formula.py` | routes, dual formulas, explicit Makespan motion, FlowTime |
| `src/direct.py` | independent search |
| `src/make_instances.py` | generates `data/instances.json` |
| `src/figure.py` | draws the figure |
| `tests/test_basic.py` | short tests: `python3 tests/test_basic.py` |
| `lean/`, `check.sh`, `STATUS.md` | partial Lean proof, its check, and its exact scope |

### Exact signs and numerical lengths

Supply feasible start and goal positions and either `'disc'` or the counterclockwise vertices of a convex polygon with interior. Contact is allowed. Integer coordinates, rationals, decimal values and finite floating-point scalars are accepted, including NumPy integers and floats via their integer or exact ratio protocols. Each part of a ratio becomes a Python integer **before** differencing, negation, ordering or multiplication. Floats describe the stored binary values. If rounding a contact point puts it inside the body, route construction rejects it. Use exact fractions for rational contact coordinates. The exact tests cover chord clipping, hull turns, endpoint insertion and candidate contact. The independent search checks final gaps by exact projection signs. It uses approximate gaps and gradients internally. For a value closer to zero than floating point can resolve, only the reported sign is meaningful.

Polygon chains retain every nonzero segment. The dual solver scales lengths before iteration. Each reported Makespan and MinMax value is at least the greater of the two endpoint displacements. MinSum and FlowTime also respect their sum. The guard compares the square of the proposed floating norm to the exact squared displacement and steps upward if necessary. This guard can raise a numerical dual estimate. It provides no certificate of optimality or of a feasible schedule at the reported time. FlowTime meeting coordinates may be rational. JSON stores display approximations.

The remaining solver, tangent angles, integration, trajectory sampling and search still use floating point. Lengths and numerical intermediates must fit in that range. FlowTime, the direct search and explicit trajectories also use absolute coordinates in floating point. A very large common offset can hide a small displacement or cause overflow even if all path lengths fit. Subtract a common origin from both robots' positions in exact arithmetic before using these routines. The solver uses an absolute tolerance with a floor of 10⁻¹⁵ in scaled units. Rounding, quadrature and search error can exceed it. Verify numerical trajectories independently, especially near contact or at extreme scales.

`makespan_motion` returns numerical samples of a candidate motion. Between two samples on an arc the motion is curved, and straight interpolation would make the discs overlap slightly. Its method `at(t)` gives the positions at any time and follows the arc. The function returns `None` for a computed time gap below 10⁻⁷ above the larger displacement, for an unusable dual point, for an integrated time below the endpoint displacement check, or for a goal error above 0.001. The first test also suppresses some strictly curved optima. An excessive goal error occurs for polygons with the maximum at |p| = 1, and it can occur for discs that touch at the start or goal when |p| is close to 1, although an explicit motion exists there.

## Lean verification

**PARTIAL.** Theorems 1, 2, 4 and 5 are each covered in part.

- **Reduction.** `Motion.finiteReduction` treats finite paired moves in common integer units. The relative path starts on the negative horizontal ray from the viewpoint and ends on the positive ray. It must have a common exterior half-plane certificate for both ends of each edge, with positive wall constants. Two supported, ordered routes with the same endpoints, contact and safety data are supplied. Lean now constructs the subdivisions and ray crossings and gives a lift on one of the routes. A single lift preserves both total displacements and bounds every cost satisfying the stated `Measure` and `Gauge` laws after clearing the denominator.
- **Makespan and MinMax.** The pointwise Makespan inequality uses a signed square comparison, including irrational roots. On fixed finite legs in rational frames, and only among competitors whose displacements and times or length bounds are integers in the chosen units, an interior stationary certificate with represented roots gives Makespan optimality and a unique schedule. Among the same integer competitors, a tight interior-weight lens certificate gives MinMax optimality, equal length totals and per-leg direction and rest conditions for every optimum in the model.
- **FlowTime.** For trajectories on an ordered clock with composable reachability and attained shortest joint and solo times at each feasible meeting, Lean equates the deadline and meeting tests and shows that a minimum is attained on either side exactly when it is attained on the other.

Constructing the routes from the bodies, continuous crossing and integration, compactness and passage to arcs, unrestricted optimization, continuous attainment and classification of optimal motions remain on paper. Lean does not certify the numerical values. Run `sh check.sh` with Python 3 and Lean 4.19.0 (core and Std). Use `lean` on PATH or set `LEAN` to the executable. See [STATUS.md](STATUS.md) for the precise models and assumptions.

Two small theorems record errors of the first version of the programs. `Motion.Square.missing` checks an integer example in which the convex hull drops both endpoints of the relative motion. `Motion.Swap.cuts_disc` checks that straight interpolation of the first two samples of the touching swap makes the discs overlap.

## Corrections of 31 December 2026

FlowTime skips a centre trial without a radial direction. The geometry uses exact signs and keeps short edges. Earlier versions could lose every edge of a tiny square or overflow on fixed-width coordinates. The revised code also checks the displacement lower bound on clear and obstructed routes. Recheck paths with very small clearances and interpret missing trajectories using the numerical limits above.

## Corrections of 25 December 2026

For polygons, `chains` failed when an endpoint was inside a hull edge; the endpoints are now kept. `makespan_motion` returned intermediate sums of a quadrature that were not all points of the motion, and the figure program joined them by straight lines; the samples now lie on the motion, and `at(t)` keeps the distance between them. It could also return a motion that misses the goal by more than 0.001, for polygons when the maximum is at |p| = 1 and for touching discs when |p| is close to 1; it now returns `None`. In the paper, the proof that p is unique in Theorem 2(b) and the order of estimate and merging in the proof of Theorem 1 were corrected. No theorem, formula value or table entry changed. These corrections and the Lean part were made after the three reviews named below.

## How this was made

**dIHlHIb**. Proofs, programs and text were written with heavy use of AI systems. Three separate AI reviews re-derived the paper proofs before the corrections and the Lean work. The first covered the reduction (it only read the limit step) and the Makespan and FlowTime formulas. The second covered a nearly final version of all proofs except that of Proposition 3, which it proposed in outline. The third covered all proofs, including that of Proposition 3, but not the text added after it on earlier work on Makespan. An independent AI reader compared the added Lean statements with the text. **No human expert or journal has reviewed this work.** Corrections are welcome as issues.

## License

Code: MIT ([LICENSE](LICENSE)). Paper, figure and this text: CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
