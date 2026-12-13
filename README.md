# Turán Pure Power Sum Constant (`C_42a`)

Lean 4.36.0 (+ Mathlib v4.36.0) formalizations of bounds on the Turán pure power sum constant $C_{42}$ ([`teorth/optimizationproblems` constant `42a`](https://teorth.github.io/optimizationproblems/constants/42a.html)).

## Contents

| Directory | Bound | Main Theorem | Palomar Config |
| :--- | :--- | :--- | :--- |
| [`lower-bound-lean/`](lower-bound-lean/) | $R_n \ge 12583/25000 = 0.50332,\ C_{42} \ge 12583/25000$ | `C42a.c42a_turan_lower_bound` | `lower-bound-lean/comparator.json` |

See [`lower-bound-lean/README.md`](lower-bound-lean/README.md) for mathematical background, proof architecture, scope, and build instructions.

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
