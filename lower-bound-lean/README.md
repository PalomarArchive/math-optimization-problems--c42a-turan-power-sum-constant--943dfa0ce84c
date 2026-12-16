# TuranPowerSum: Uniform Lower Bound `R_n >= 12583/25000` and `C_42 >= 12583/25000`

For every $n \ge 1$, this Lean 4.36.0 (`Mathlib v4.36.0`) formalization proves $R_n \ge 12583/25000 = 0.50332$ and $C_{42} = \limsup_{n \to \infty} R_n \ge 12583/25000$ for Turán's pure power sum problem ([`teorth/optimizationproblems` constant `42a`](https://teorth.github.io/optimizationproblems/constants/42a.html), Erdős Problem #519). It combines Biró's summed Newton identities with a 48-slab, 78,523-cell exact integer interval cover checked inside the Lean kernel.

## Mathematical Background & Result

For $n \ge 1$ and complex numbers $z_1, \dots, z_n \in \mathbb{C}$ with $\max_i |z_i| = 1$, Turán's pure power sum constant is

$$R_n := \inf_{\max_i |z_i| = 1} \max_{1 \le k \le n} \left|\sum_{i=1}^n z_i^k\right|, \qquad C_{42} := \limsup_{n \to \infty} R_n.$$

(`constants/42a.md` writes $\min$ instead of $\inf$; for fixed $n \ge 1$, the normalized tuple set $\{z \in \mathbb{C}^n : \max_i |z_i| = 1\}$ is compact and nonempty, and the objective is continuous, so the infimum equals the minimum.) Classical lower bounds include $C_{42} \ge \pi/8$ (Atkinson 1969), $R_n \ge 1/2$ (Biró 1994), and $C_{42} > 1/2$ via the first-escape summed Newton identity method (Biró 2000). Subsequent explicit bounds (`*` denotes an unrefereed candidate entry on `teorth/optimizationproblems`) gave $(1/2 + 2^{-4096})^*$ (Pinho 2026), $501/1000 = 0.501^*$ (Huang 2026), $401/800 = 0.50125^*$ (Feng 2026), and $251/500 = 0.502^*$ (Eriksson 2026, `[Eri42a2026]`). On the upper-bound side, the problem table lists candidate asymptotic upper bounds $0.6863607438^*$ (`[C42rev26]`) and $0.68636074237^*$ (`[NW2026-42a]`).

Setting $q := 12583/25000 = 0.50332$, the main theorem `C42a.c42a_turan_lower_bound` gives:

$$R_n \ge q \quad (\forall n \ge 1), \qquad C_{42} = \limsup_{n \to \infty} R_n \ge q.$$

## Proof Architecture

The proof in `Solution.lean` imports `TuranPowerSum.CoverChainAndMain` (`Solution.lean` does not import `Challenge.lean`) and has five stages:

1. **Normalization & Biró's Summed Newton Identities (`NewtonBiro`)**:
   Mirrors `Challenge.lean` (`powerSum`, `maxPowerSum`, `turanR`, `turanC42`), normalizes any tuple with $\max_i |z_i| = 1$ to $z_0 = 1$, and proves polynomial Newton identities together with Biró's summed identities `biro_N1` and `biro_N2`.
2. **First-Escape Extraction & Pre-Escape Bounds (`EscapePrefix`, `EscapeIndex`, `HarmonicAndIHi`, `EscapeDataBasics`, `PythagoreanAndVBounds`, `SecondMomentBounds`)**:
   Extracts the first escape index $k \ge 2$ beyond angle $\pi/4$ ($r = 1/\sqrt{2}$), proves an elementary harmonic upper bound on $1/k$ ($\alpha = 2/3$, $\varepsilon = 3/10$, using a rational comparison cutoff at $m = 19$ extended to all required indices), and establishes pre-escape Pythagorean, second-moment, and monotone $v$-chain bounds.
3. **Complex Disk Containment & Outer-Arc Exclusion (`ComplexDiskBasics`, `Disk2Containment`, `OuterArcAndRules`, `Disk1Identity`, `Disk1AndM2a`, `Stage2DisksAndRules`)**:
   Applies conjugation symmetry to assume $\operatorname{Im}(\mu) \ge 0$, proves the sum-of-squares parametrization of $\mu$, establishes per-slab outer-arc exclusion (`checkOuterArc`, forcing $|\operatorname{Im}(y)| \le 44/100$ with positive real square root), proves Disk 1 and Disk 2 containment, and formalizes four box-refutation rules: Rule 0 (`remNum.hi < 0`, 1,063 boxes), Rule 1 ($|w_0|$ exceedance, 1,207 boxes), Rule 2 (triangle-inequality disk disjointness, 10,899 boxes), and Rule 3 (separating-hyperplane refutation, 65,354 boxes).
4. **Fixed-Point Interval Engine & 48-Slab Cover Certificate (`FixedPointCore`, `IntervalChecksAndMem`, `CoverCertOps`, 48 slabs across 186 `Slab*Part*` files, `AllSlabs`)**:
   Implements exact fixed-point interval checks (`Iv`, `Box7`) using integer arithmetic at scale $10^{12}$; the enclosure soundness lemmas for multiplication, positive division, and square roots are proved in this repository's `FixedPointCore` and `IntervalChecksAndMem` modules using Mathlib (`FixedPointCore.lean` imports `Mathlib.Analysis.Real.Sqrt`). Each box uses a 72-bit coordinate payload; the packed cell code adds 2 rule bits and 3 `m2Mode` bits (up to 77 bits total, stored as arbitrary-precision `Nat`). A bottom-up dyadic sibling-coalescing cover verifier covers $t \in [0, 4697/10^6]$ across 48 contiguous slabs (78,523 terminal boxes across 186 `Slab*Part*` certificate modules), checked via `decide +kernel`.
5. **Soundness Bridge & Main Assembly (`LeafStage2AndLeafSound`, `CoverChainAndMain`, `Solution`, `AxiomAudit`)**:
   Proves `checkLeaf_sound`, `checkSlab_sound`, and `checkContiguous_sound` to refute any normalized tuple with `maxPowerSum ≤ 12583/25000`, yielding `turanR_ge_12583_25000`, `turanC42_ge_12583_25000`, and `C42a.c42a_turan_lower_bound`.

## Scope & Limitations

- Offline branch-and-bound discovery of the 48-slab / 78,523-box certificate lies outside the kernel; every interval operation, cover contiguity check, and analytic reduction is verified in Lean.
- The proof establishes only a lower bound; the exact value of $C_{42}$ remains open (current tabulated candidate upper bound $0.68636074237^*$, `[NW2026-42a]`).

## Verification & Building

`Solution.lean` and its imports use only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`, `native_decide`, or floating-point arithmetic (`Challenge.lean` retains the intentional `sorry` placeholder for Comparator checking). `AxiomAudit.lean` locks the expected axiom output via `#guard_msgs`.

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
