module

public import TuranPowerSum.CoverChainAndMain

@[expose] public section

namespace C42a

abbrev TargetStatement : Prop :=
  (∀ (n : ℕ) (hn : 1 ≤ n), (12583 : ℝ) / 25000 ≤ turanR n hn) ∧
  (12583 : ℝ) / 25000 ≤ turanC42

theorem c42a_turan_uniform_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    (12583 : ℝ) / 25000 ≤ turanR n hn :=
  turanR_ge_12583_25000 n hn

theorem c42a_turan_lower_bound : TargetStatement :=
  ⟨turanR_ge_12583_25000, turanC42_ge_12583_25000⟩

end C42a
