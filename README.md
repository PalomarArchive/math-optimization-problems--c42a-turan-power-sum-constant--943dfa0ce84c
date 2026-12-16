# Turán Pure Power Sum Constant (`C_42a`)

A Lean 4.36.0 (`Mathlib v4.36.0`) formalization of a uniform lower bound on Turán's pure power sum constant $C_{42}$ ([`teorth/optimizationproblems` constant `42a`](https://teorth.github.io/optimizationproblems/constants/42a.html)).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`lower-bound-lean/`](lower-bound-lean/) | $R_n \ge 12583/25000 = 0.50332,\ C_{42} \ge 12583/25000$ | `C42a.c42a_turan_lower_bound` | `lower-bound-lean/comparator.json` |

This is a lower bound; the exact value of $C_{42}$ remains open (the sharpest tabulated candidate upper bound on `constants/42a.md` is $0.68636074237^*$, `[NW2026-42a]`). See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for mathematical background, proof architecture, scope, and build instructions.

## Building

```bash
cd lower-bound-lean
lake build
```

## AI Assistance

Prepared with AI assistance.

---

## License

This work is licensed under [CC-BY-NC-SA-4.0](LICENSE) (Creative Commons Attribution-NonCommercial-ShareAlike 4.0 International).
