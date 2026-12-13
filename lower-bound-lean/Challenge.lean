module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Palomar Challenge: Turán's Pure Power Sum Lower Bound (`C_42 ≥ 12583/25000`)

Canonical specification matching `teorth/optimizationproblems` constant `42a` (Erdős Problem #519):
for `powerSum z k = ∑ i : Fin n, z i ^ k` and
`R_n = inf_{max_i |z_i| = 1} max_{1 ≤ k ≤ n} |powerSum z k|`, `C_42 = limsup_{n → ∞} R_n`.
Proves the uniform lower bound `12583/25000 ≤ R_n` for all `n ≥ 1` and `12583/25000 ≤ C_42`.
-/

@[expose] public section

namespace C42a

/-- The `k`-th pure power sum `∑_{i=1}^n z_i^k` of a complex `n`-tuple. -/
def powerSum {n : ℕ} (z : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, z i ^ k

/-- The maximum modulus `max_{1 ≤ k ≤ n} |∑_{i=1}^n z_i^k|` for `n ≥ 1`. -/
noncomputable def maxPowerSum {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : ℝ :=
  (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩ (fun k => ‖powerSum z k‖)

/-- The `n`-th Turán pure power sum minimax constant
`R_n = inf_{max_i |z_i| = 1} max_{1 ≤ k ≤ n} |∑_{i=1}^n z_i^k|`. -/
noncomputable def turanR (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  sInf {M : ℝ | ∃ z : Fin n → ℂ,
    (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z i‖) = 1) ∧
    M = maxPowerSum hn z}

/-- Turán's pure power sum constant `C_42 = limsup_{n → ∞} R_n` (Erdős problem #519). -/
noncomputable def turanC42 : ℝ :=
  Filter.limsup (fun n : ℕ => if h : 1 ≤ n then turanR n h else 0) Filter.atTop

/-- Principal statement combining the uniform lower bound `R_n ≥ 12583/25000` for every
positive integer `n ≥ 1` and the asymptotic constant bound `C_42 = limsup_{n → ∞} R_n ≥ 12583/25000`. -/
abbrev TargetStatement : Prop :=
  (∀ (n : ℕ) (hn : 1 ≤ n), (12583 : ℝ) / 25000 ≤ turanR n hn) ∧
  (12583 : ℝ) / 25000 ≤ turanC42

/-- Main lower bound for Turán's pure power sum constant (`C_42a`, Erdős problem #519):
`R_n ≥ 12583/25000` for all `n ≥ 1` and `C_42 ≥ 12583/25000`. -/
theorem c42a_turan_lower_bound : TargetStatement := by
  sorry

end C42a
