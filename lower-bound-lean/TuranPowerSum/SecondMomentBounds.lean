module

public import TuranPowerSum.PythagoreanAndVBounds


@[expose] public section

namespace C42a

open scoped BigOperators

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

lemma M2_div_le_mNorm : E.M2 / ((E.k : ℝ) ^ 2 * E.A) ≤ E.mNorm := by
  unfold mNorm M2 M
  have h1 : ∑ j ∈ Finset.range E.k, (j : ℝ) ^ 2 * aSeq hn z j ≤
      (E.k : ℝ) * ∑ j ∈ Finset.range E.k, (j : ℝ) * aSeq hn z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjk : (j : ℝ) ≤ (E.k : ℝ) := by exact_mod_cast (Finset.mem_range.1 hj).le
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjk (Nat.cast_nonneg j)) (aSeq_nonneg hn z j)
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 E.kA_pos.le
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos) E.kA_pos]; linarith

private lemma M2_W1_W_identity :
    E.M2 + 2 * (∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j) + E.W = (E.k : ℝ) ^ 2 * E.A := by
  have hgen : ∀ m, 1 ≤ m →
      (∑ j ∈ Finset.range m, (j : ℝ) ^ 2 * aSeq hn z j) +
        2 * (∑ j ∈ Finset.range m, (j : ℝ) * ASeq hn z j) +
        (∑ j ∈ Finset.range m, ASeq hn z j) = (m : ℝ) ^ 2 * ASeq hn z (m - 1) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [ASeq_zero]
      | succ q =>
        have h1 := ih (by omega); simp only [Nat.add_sub_cancel] at h1 ⊢
        rw [Finset.sum_range_succ (f := fun j => (j : ℝ) ^ 2 * aSeq hn z j),
            Finset.sum_range_succ (f := fun j => (j : ℝ) * ASeq hn z j),
            Finset.sum_range_succ (f := fun j => ASeq hn z j)]
        have hAs := ASeq_succ hn z q; push_cast at h1 ⊢; linear_combination h1 - ((q : ℝ) + 1) ^ 2 * hAs
  exact hgen E.k (by have := E.hk2; omega)

private lemma rW1_ge_V1m :
    (∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * XSeq hn z (j - 1)) -
      min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A ≤
      rVal * ∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j := by
  have hV1_ge : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * XSeq hn z (j - 1) ≤
      ∑ j ∈ Finset.range E.k, (j : ℝ) * XSeq hn z j := by
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
    have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]; have := E.hk2; omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; simp only [Nat.cast_zero, zero_mul, zero_add]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left (E.hXmono j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2) (Nat.cast_nonneg j)
  have hdel_le1 : ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j ≤ (1 / 2 : ℝ) * (E.k : ℝ) ^ 2 * E.t * E.A := by
    have h1 : ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j ≤ ∑ j ∈ Finset.range E.k, (j : ℝ) * (E.t * E.A) :=
      Finset.sum_le_sum fun j hj => by rw [E.tA_eq]; exact mul_le_mul_of_nonneg_left (E.hdel j (Finset.mem_range.1 hj)).2 (Nat.cast_nonneg j)
    rw [← Finset.sum_mul] at h1
    have hsumj := sum_range_id_real E.k
    have hle : ∑ j ∈ Finset.range E.k, (j : ℝ) ≤ (1 / 2 : ℝ) * (E.k : ℝ) ^ 2 := by have := E.kR_pos.le; nlinarith
    calc ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j
        ≤ (∑ j ∈ Finset.range E.k, (j : ℝ)) * (E.t * E.A) := h1
      _ ≤ ((1 / 2 : ℝ) * (E.k : ℝ) ^ 2) * (E.t * E.A) := mul_le_mul_of_nonneg_right hle (mul_nonneg E.t_pos.le E.A_pos.le)
      _ = (1 / 2 : ℝ) * (E.k : ℝ) ^ 2 * E.t * E.A := by ring
  have hdel_le2 : ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j ≤ E.th * (E.k : ℝ) ^ 2 * E.t * E.A := by
    have h1 : ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j ≤ ∑ j ∈ Finset.range E.k, (E.k : ℝ) * deltaSeq hn z j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjk : (j : ℝ) ≤ (E.k : ℝ) := by exact_mod_cast (Finset.mem_range.1 hj).le
      exact mul_le_mul_of_nonneg_right hjk (by linarith [(E.hdel j (Finset.mem_range.1 hj)).1, rVal_lt_one])
    rw [← Finset.mul_sum, ← E.V_sub_rW_eq, E.V_sub_rW_eq_th] at h1; linarith
  have hdel_min : ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j ≤
      min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A := by
    by_cases h : (1 / 2 : ℝ) ≤ E.th
    · rw [min_eq_left h]; exact hdel_le1
    · rw [min_eq_right (le_of_not_ge h)]; exact hdel_le2
  have hdiff : (∑ j ∈ Finset.range E.k, (j : ℝ) * XSeq hn z j) -
      rVal * (∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j) =
      ∑ j ∈ Finset.range E.k, (j : ℝ) * deltaSeq hn z j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by unfold deltaSeq; ring
  linarith

lemma M2_eq_Ico : E.M2 = ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) ^ 2 * aSeq hn z j := by
  unfold M2
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]; have := E.hk2; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; simp

private lemma W_ge_lower :
    max 0 ((E.v - E.th * E.t) / rVal) * (1 / (E.k : ℝ)) * ((E.k : ℝ) ^ 2 * E.A) ≤ E.W := by
  have hW_nn : 0 ≤ E.W := Finset.sum_nonneg fun j _ => (ASeq_pos hn z j).le
  have hW_eq : (E.v - E.th * E.t) / rVal = E.W / ((E.k : ℝ) * E.A) := E.W_div_kA_eq.symm
  rw [max_eq_right (by rw [hW_eq]; exact div_nonneg hW_nn E.kA_pos.le), hW_eq]
  have h1 : E.W / ((E.k : ℝ) * E.A) * (1 / (E.k : ℝ)) * ((E.k : ℝ) ^ 2 * E.A) = E.W := by
    field_simp [E.A_pos.ne', E.kR_pos.ne']
  linarith

private lemma gamM_Vm_eq_M : E.gamM * E.Vm = E.M := by
  have hVm : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  have hM : E.M = (E.k : ℝ) * E.A * E.mNorm := by unfold mNorm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  calc E.gamM * E.Vm = (E.k : ℝ) * E.A * (E.gamM * E.vm) := by rw [hVm]; ring
    _ = (E.k : ℝ) * E.A * E.mNorm := by rw [E.gamM_mul_vm]
    _ = E.M := hM.symm

theorem M2_div_le_m2a (cSh : ℝ) :
    E.M2 / ((E.k : ℝ) ^ 2 * E.A) ≤
      (1 - max 0 ((E.v - E.th * E.t) / rVal) * (1 / (E.k : ℝ)) +
        4 * (cSh * (E.gamM - rVal) * E.vm + Real.sqrt (E.s * (1 / 3 - cSh + cSh ^ 2) * E.Q0)) +
        2 * min (1 / 2 : ℝ) E.th * E.t / rVal) / 5 := by
  set V1m := ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * XSeq hn z (j - 1)
  set b2r := cSh * (E.gamM - rVal) * E.vm + Real.sqrt (E.s * (1 / 3 - cSh + cSh ^ 2) * E.Q0)
  have hsplit : E.M2 - rVal * V1m = cSh * (E.k : ℝ) * (E.M - rVal * E.Vm) +
      ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) - cSh * (E.k : ℝ)) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) := by
    rw [E.M2_eq_Ico, E.M_eq_Ico]; unfold V1m Vm
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hshift : cSh * (E.k : ℝ) * (E.M - rVal * E.Vm) = cSh * (E.gamM - rVal) * E.vm * ((E.k : ℝ) ^ 2 * E.A) := by
    have hM := E.gamM_Vm_eq_M
    have hVm : E.Vm = E.vm * ((E.k : ℝ) * E.A) := by unfold vm; exact (div_mul_cancel₀ E.Vm E.kA_pos.ne').symm
    rw [← hM, hVm]; ring
  have hcs := weighted_cauchy_schwarz_sq (Finset.Ico 1 E.k) (fun j => XSeq hn z (j - 1))
    (fun j => (j : ℝ) - cSh * (E.k : ℝ)) (fun j => (j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))
    (fun j hj => E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega))
  have hsum1 : ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * ((j : ℝ) - cSh * (E.k : ℝ)) ^ 2 ≤
      E.s * E.A * ((E.k : ℝ) ^ 3 * (1 / 3 - cSh + cSh ^ 2)) := by
    calc ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * ((j : ℝ) - cSh * (E.k : ℝ)) ^ 2
        ≤ ∑ j ∈ Finset.Ico 1 E.k, (E.s * E.A) * ((j : ℝ) - cSh * (E.k : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (E.X_le_sA (by have := (Finset.mem_Ico.1 hj).2; omega)) (sq_nonneg _)
      _ = (E.s * E.A) * ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) - cSh * (E.k : ℝ)) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Ico_shift_sq_le (by have := E.hk2; omega) cSh) (mul_nonneg E.s_pos.le E.A_pos.le)
  have hsum2 : ∑ j ∈ Finset.Ico 1 E.k,
      ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤ (E.k : ℝ) * E.A * E.Q0 := by
    have h1 := mul_le_mul_of_nonneg_left E.sum_R1_le_Q0 E.kA_pos.le
    rwa [← mul_assoc, mul_one_div_cancel E.kA_pos.ne', one_mul] at h1
  have hQ0_nn : 0 ≤ E.Q0 := by
    have := E.remNum_nonneg; unfold remNum at this; nlinarith [mul_nonneg (sq_nonneg (E.gamM - rVal)) E.vm_pos.le]
  have hcoeff_nn : 0 ≤ 1 / 3 - cSh + cSh ^ 2 := by nlinarith [sq_nonneg (cSh - 1 / 2)]
  have hsum2_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 E.k,
      ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) :=
    Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).le
  have hcs_le : (∑ j ∈ Finset.Ico 1 E.k,
      ((j : ℝ) - cSh * (E.k : ℝ)) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))) ^ 2 ≤
      ((E.k : ℝ) ^ 2 * E.A * Real.sqrt (E.s * (1 / 3 - cSh + cSh ^ 2) * E.Q0)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity [E.s_pos])]
    calc _ ≤ (∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * ((j : ℝ) - cSh * (E.k : ℝ)) ^ 2) *
          (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) := hcs
      _ ≤ (E.s * E.A * ((E.k : ℝ) ^ 3 * (1 / 3 - cSh + cSh ^ 2))) * ((E.k : ℝ) * E.A * E.Q0) :=
          mul_le_mul hsum1 hsum2 hsum2_nn (by positivity [E.s_pos, E.A_pos, E.kR_pos])
      _ = ((E.k : ℝ) ^ 2 * E.A) ^ 2 * (E.s * (1 / 3 - cSh + cSh ^ 2) * E.Q0) := by ring
  have hcs_lin := le_of_sq_le_sq hcs_le (by positivity [E.kR_pos, E.A_pos])
  have hrV1m : E.M2 - (E.k : ℝ) ^ 2 * E.A * b2r ≤ rVal * V1m := by dsimp only [b2r]; linarith
  have hrW1 := E.rW1_ge_V1m
  have h2W1 : 4 * (E.M2 - (E.k : ℝ) ^ 2 * E.A * b2r) - 2 * min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A / rVal ≤
      2 * ∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j := by
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrW1 rVal_pos.le) (by norm_num : (0 : ℝ) ≤ 2)
    have hW1_eq : 2 * (rVal * (∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j) / rVal) =
        2 * ∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j := by rw [mul_div_cancel_left₀ _ rVal_pos.ne']
    have hV1_eq : 2 * (V1m / rVal) = 4 * (rVal * V1m) := by
      have hr2 : 2 / rVal = 4 * rVal := by rw [div_eq_iff rVal_pos.ne']; linarith [rVal_mul_self]
      calc 2 * (V1m / rVal) = (2 / rVal) * V1m := by ring
        _ = (4 * rVal) * V1m := by rw [hr2]
        _ = 4 * (rVal * V1m) := by ring
    rw [hW1_eq, sub_div, mul_sub, hV1_eq] at h2
    have hmin_eq : 2 * (min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A / rVal) =
        2 * min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A / rVal := by ring
    linarith
  have hW_ge := E.W_ge_lower; have hid := E.M2_W1_W_identity
  rw [div_le_iff₀ (mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos)]
  have hring : (2 * min (1 / 2 : ℝ) E.th * E.t / rVal) * ((E.k : ℝ) ^ 2 * E.A) =
      2 * min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A / rVal := by ring
  linarith

theorem M2_div_le_m2b :
    let cg := 2 / (rVal * E.gamM)
    E.M2 / ((E.k : ℝ) ^ 2 * E.A) ≤
      (1 - max 0 ((E.v - E.th * E.t) / rVal) * (1 / (E.k : ℝ)) +
        cg * Real.sqrt (E.s * E.remVar * E.v / 12) + 2 * min (1 / 2 : ℝ) E.th * E.t / rVal) / (1 + cg) := by
  intro cg
  set V1m := ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * XSeq hn z (j - 1)
  set b2g := Real.sqrt (E.s * E.remVar * E.v / 12)
  have hsum_zero : ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← E.M_eq_Ico]; change E.M - E.gamM * E.Vm = 0
    linarith [E.gamM_Vm_eq_M]
  have hsplit : E.M2 - E.gamM * V1m =
      ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) * ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) := by
    have h1 : E.M2 - E.gamM * V1m =
        (1 / 2 : ℝ) * (E.k : ℝ) * (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1))) +
          ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) * ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) := by
      rw [E.M2_eq_Ico]; unfold V1m
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_zero, mul_zero, zero_add] at h1; exact h1
  have hcs := weighted_cauchy_schwarz_sq (Finset.Ico 1 E.k) (fun j => XSeq hn z (j - 1))
    (fun j => (j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) (fun j => (j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1))
    (fun j hj => E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega))
  have hsum1 : ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * ((j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) ^ 2 ≤
      E.s * E.A * ((E.k : ℝ) ^ 3 * (1 / 12 : ℝ)) := by
    have hsh : ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) ^ 2 ≤ (E.k : ℝ) ^ 3 * (1 / 12 : ℝ) := by
      have h0 := sum_Ico_shift_sq_le (k := E.k) (by have := E.hk2; omega) (1 / 2 : ℝ)
      rwa [show (1 / 3 : ℝ) - 1 / 2 + (1 / 2) ^ 2 = 1 / 12 by norm_num] at h0
    calc ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * ((j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) ^ 2
        ≤ ∑ j ∈ Finset.Ico 1 E.k, (E.s * E.A) * ((j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
            (E.X_le_sA (by have := (Finset.mem_Ico.1 hj).2; omega)) (sq_nonneg _)
      _ = (E.s * E.A) * ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hsh (mul_nonneg E.s_pos.le E.A_pos.le)
  have hsum2 : ∑ j ∈ Finset.Ico 1 E.k,
      ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      (E.k : ℝ) * E.A * (E.remVar * E.v) := by
    rw [show E.remVar * E.v = E.remNum from div_mul_cancel₀ _ E.v_pos.ne']
    have h1 := mul_le_mul_of_nonneg_left E.pythagorean_P1 E.kA_pos.le
    rwa [← mul_assoc, mul_one_div_cancel E.kA_pos.ne', one_mul] at h1
  have hsum2_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 E.k,
      ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) :=
    Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).le
  have hcs_le : (E.M2 - E.gamM * V1m) ^ 2 ≤ ((E.k : ℝ) ^ 2 * E.A * b2g) ^ 2 := by
    rw [hsplit]; dsimp only [b2g]; rw [mul_pow, Real.sq_sqrt (by positivity [E.s_pos, E.remVar_nonneg, E.v_pos])]
    calc _ ≤ (∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * ((j : ℝ) - (1 / 2 : ℝ) * (E.k : ℝ)) ^ 2) *
          (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) := hcs
      _ ≤ (E.s * E.A * ((E.k : ℝ) ^ 3 * (1 / 12 : ℝ))) * ((E.k : ℝ) * E.A * (E.remVar * E.v)) :=
          mul_le_mul hsum1 hsum2 hsum2_nn (by positivity [E.s_pos, E.A_pos, E.kR_pos])
      _ = ((E.k : ℝ) ^ 2 * E.A) ^ 2 * (E.s * E.remVar * E.v / 12) := by ring
  have hlin : E.M2 - (E.k : ℝ) ^ 2 * E.A * b2g ≤ E.gamM * V1m := by
    have := le_of_sq_le_sq hcs_le (by positivity [E.kR_pos, E.A_pos]); linarith
  have hV1m : (E.M2 - (E.k : ℝ) ^ 2 * E.A * b2g) / E.gamM ≤ V1m := by rw [div_le_iff₀ E.gamM_pos]; linarith
  have hrW1 := E.rW1_ge_V1m
  have h2W1 : cg * (E.M2 - (E.k : ℝ) ^ 2 * E.A * b2g) - 2 * min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A / rVal ≤
      2 * ∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j := by
    have h2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hrW1 rVal_pos.le) (by norm_num : (0 : ℝ) ≤ 2)
    have hW1_eq : 2 * (rVal * (∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j) / rVal) =
        2 * ∑ j ∈ Finset.range E.k, (j : ℝ) * ASeq hn z j := by rw [mul_div_cancel_left₀ _ rVal_pos.ne']
    rw [hW1_eq, sub_div, mul_sub] at h2
    have hcg_V : cg * (E.M2 - (E.k : ℝ) ^ 2 * E.A * b2g) ≤ 2 * (V1m / rVal) := by
      have h1 := mul_le_mul_of_nonneg_left hV1m (by positivity [rVal_pos] : 0 ≤ 2 / rVal)
      dsimp only [cg]
      have hL : 2 / (rVal * E.gamM) * (E.M2 - (E.k : ℝ) ^ 2 * E.A * b2g) =
          2 / rVal * ((E.M2 - (E.k : ℝ) ^ 2 * E.A * b2g) / E.gamM) := by ring
      have hR : 2 / rVal * V1m = 2 * (V1m / rVal) := by ring
      linarith
    have hmin_eq : 2 * (min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A / rVal) =
        2 * min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A / rVal := by ring
    linarith
  have hW_ge := E.W_ge_lower; have hid := E.M2_W1_W_identity
  have hk2A_pos : 0 < (E.k : ℝ) ^ 2 * E.A := mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos
  have h1cg_pos : 0 < 1 + cg := by dsimp only [cg]; positivity [rVal_pos, E.gamM_pos]
  rw [div_le_div_iff₀ hk2A_pos h1cg_pos]
  have hring : (2 * min (1 / 2 : ℝ) E.th * E.t / rVal) * ((E.k : ℝ) ^ 2 * E.A) =
      2 * min (1 / 2 : ℝ) E.th * (E.k : ℝ) ^ 2 * E.t * E.A / rVal := by ring
  nlinarith

end EscapeData

end C42a
