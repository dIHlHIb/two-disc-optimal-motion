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

This checks the central lemma in exact arithmetic, evaluates the formulas on 20 instances, and compares them with a separate program that searches the four-dimensional configuration space directly and shares no code with the formulas. A motion found by the search bounds the true optimum from above, up to rounding. The run fails if its value is more than 10⁻⁶ below our numerical value of the formula. For FlowTime that value comes from a local search itself, so such a failure can also mean that this search missed the minimum. It takes a few minutes at most on one core. `python3 run_all.py --full` uses one more refinement level and gives the numbers of the table in the paper (stored in `data/results.json`).

| File | Content |
|---|---|
| `src/formula.py` | routes, dual formulas, explicit Makespan motion, FlowTime |
| `src/direct.py` | independent search |
| `src/make_instances.py` | generates `data/instances.json` |
| `src/figure.py` | draws the figure |
| `tests/test_basic.py` | short tests: `python3 tests/test_basic.py` |

## How this was made

Proofs, programs and text were produced with heavy use of AI systems. Three separate AI reviews re-derived the proofs: the first covered the reduction (it only read the limit step) and the Makespan and FlowTime formulas; the second covered a nearly final version of all proofs except that of Proposition 3, which it proposed in outline; the third covered all proofs, including that of Proposition 3, but not the text added after it on earlier work on Makespan. **No human expert and no journal has reviewed this work.** Corrections are welcome as issues.

## License

Code: MIT ([LICENSE](LICENSE)). Paper, figure and this text: CC BY 4.0 ([LICENSE-TEXT](LICENSE-TEXT)).
