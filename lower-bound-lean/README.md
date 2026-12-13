# TuranPowerSum: Uniform Lower Bound `R_n >= 12583/25000` and `C_42 >= 12583/25000`

This Lean 4.36.0 (Mathlib `v4.36.0`) formalization establishes the unconditional uniform lower bound $R_n \ge 12583/25000 = 0.50332$ for every positive integer $n \ge 1$ and the asymptotic constant bound $C_{42} = \limsup_{n \to \infty} R_n \ge 12583/25000$ for Turán's pure power sum problem (`teorth/optimizationproblems` constant `42a`, Erdős Problem #519). The proof depends strictly on standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) without `native_decide` or floating-point arithmetic, combining Biró's summed Newton identities with a 48-slab, 78,523-cell exact integer interval cover checked inside the Lean kernel.

## Mathematical Background & Result

For a positive integer $n \ge 1$ and complex numbers $z_1, \dots, z_n \in \mathbb{C}$ with $\max_i |z_i| = 1$, Turán's pure power sum minimax constant is

$$R_n := \inf_{\max_i |z_i| = 1} \max_{1 \le k \le n} \left|\sum_{i=1}^n z_i^k\right|, \qquad C_{42} := \limsup_{n \to \infty} R_n,$$

tracked as constant `42a` in [`teorth/optimizationproblems`](https://teorth.github.io/optimizationproblems/constants/42a.html) (Erdős Problem #519). Classical lower bounds include $C_{42} \ge \pi/8$ (Atkinson 1969), $R_n \ge 1/2$ (Biró 1994), and $C_{42} > 1/2$ via the first-escape summed Newton identity method (Biró 2000). Subsequent explicit bounds (where an asterisk `*` denotes an unrefereed candidate entry on `teorth/optimizationproblems`) gave $(1/2 + 2^{-4096})^*$ (Pinho 2026), $501/1000 = 0.501^*$ (Huang 2026), $401/800 = 0.50125^*$ (Feng 2026), and $251/500 = 0.502^*$ (Eriksson 2026, `[Eri42a2026]`). The problem table records a candidate asymptotic upper bound of $0.6863607438^*$ (`[C42rev26]`).

This formalization proves unconditionally (`C42a.c42a_turan_lower_bound`):

$$R_n \ge \frac{12583}{25000} = 0.50332 \quad (\forall n \ge 1), \qquad C_{42} = \limsup_{n \to \infty} R_n \ge \frac{12583}{25000} = 0.50332.$$

## Proof Architecture

The formal proof in `Solution.lean` imports `TuranPowerSum.CoverChainAndMain` (with `Challenge.lean` unimported) and proceeds in five self-contained stages:

1. **Normalization & Biró's Summed Newton Identities (`NewtonBiro`)**:
   Mirrors `Challenge.lean` (`powerSum`, `maxPowerSum`, `turanR`, `turanC42`), normalizes any tuple with $\max_i |z_i| = 1$ to $z_0 = 1$, and proves polynomial Newton identities together with Biró's summed identities `biro_N1` and `biro_N2`.
2. **First-Escape Extraction & Pre-Escape Bounds (`EscapePrefix`, `EscapeIndex`, `HarmonicAndIHi`, `EscapeDataBasics`, `PythagoreanAndVBounds`, `SecondMomentBounds`)**:
   Extracts the first escape index $k \ge 2$ beyond angle $\pi/4$ ($r = 1/\sqrt{2}$), proves an elementary rational harmonic upper bound on $1/k$ at $\alpha = 2/3$, $\varepsilon = 3/10$, $m = 19$, and establishes pre-escape Pythagorean, second-moment, and monotone $v$-chain bounds.
3. **Complex Disk Containment & Outer-Arc Exclusion (`ComplexDiskBasics`, `Disk2Containment`, `OuterArcAndRules`, `Disk1Identity`, `Disk1AndM2a`, `Stage2DisksAndRules`)**:
   Applies conjugation symmetry to assume $\operatorname{Im}(\mu) \ge 0$, proves the sum-of-squares parametrization of $\mu$, establishes per-slab outer-arc exclusion (`checkOuterArc`, forcing $|\operatorname{Im}(y)| \le 44/100$ with positive real square root), proves Disk 1 and Disk 2 containment, and formalizes four box-refutation rules: Rule 0 (negative nonnegativity slack, 1,063 boxes), Rule 1 ($|w_0|$ exceedance, 1,207 boxes), Rule 2 (triangle-inequality disk disjointness, 10,899 boxes), and Rule 3 (separating-hyperplane refutation, 65,354 boxes).
4. **Fixed-Point Interval Engine & 48-Slab Cover Certificate (`FixedPointCore`, `IntervalChecksAndMem`, `CoverCertOps`, `Slab00Part0`..`Slab47Part0`, `AllSlabs`)**:
   Implements pure-`Init` $10^{-12}$ fixed-point integer interval arithmetic (`Iv`, `Box7`), 72-bit packed hexadecimal box decoding, and a bottom-up dyadic sibling-coalescing cover verifier covering the escape-time parameter interval $t \in [0, 4697/10^6]$ across 48 contiguous slabs (78,523 terminal boxes across 186 `Slab*Part*` certificate modules), checked inside the Lean 4.36.0 kernel via `decide +kernel`.
5. **Soundness Bridge & Main Assembly (`LeafStage2AndLeafSound`, `CoverChainAndMain`, `Solution`, `AxiomAudit`)**:
   Proves `checkLeaf_sound`, `checkSlab_sound`, and `checkContiguous_sound` to refute any normalized tuple with `maxPowerSum ≤ 12583/25000`, yielding `turanR_ge_12583_25000`, `turanC42_ge_12583_25000`, and `C42a.c42a_turan_lower_bound`.

## Scope & Limitations

- The proof holds unconditionally for all integers $n \ge 1$ under standard Lean 4 foundations (`propext`, `Classical.choice`, `Quot.sound`). Offline branch-and-bound discovery of the 48-slab / 78,523-box certificate lies outside the kernel; every interval operation, cover contiguity check, and analytic reduction is verified inside Lean 4.36.0.
- The proved lower bound $C_{42} \ge 12583/25000 = 0.50332$ remains well below the tabulated candidate asymptotic upper bound $0.6863607438^*$ (`[C42rev26]`) and does not determine the exact value of $C_{42}$.
- Machine-checked in Lean 4.36.0 under standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Building

```bash
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](../LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
