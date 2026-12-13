module

public import TuranPowerSum.NewtonBiro
public import TuranPowerSum.IntervalChecksAndMem


@[expose] public section

namespace C42a

open scoped BigOperators

noncomputable abbrev qVal : ℝ := (12583 : ℝ) / 25000
noncomputable abbrev rVal : ℝ := 1 / Real.sqrt 2
noncomputable abbrev xiVal : ℝ := qVal ^ 2 - 1 / 4
noncomputable abbrev cVal : ℝ := (9653 : ℝ) / 10000

lemma rVal_pos : 0 < rVal := by unfold rVal; positivity
lemma rVal_sq : rVal ^ 2 = 1 / 2 := by unfold rVal; rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
lemma rVal_mul_self : rVal * rVal = 1 / 2 := by rw [← sq, rVal_sq]

lemma qVal_lt_rVal : qVal < rVal := by
  have h1 : qVal ^ 2 < rVal ^ 2 := by rw [rVal_sq]; unfold qVal; norm_num
  have hq : 0 ≤ qVal := by unfold qVal; norm_num
  nlinarith [rVal_pos]

lemma rVal_lt_one : rVal < 1 := by
  have h1 : rVal ^ 2 < 1 ^ 2 := by rw [rVal_sq]; norm_num
  nlinarith [rVal_pos]

lemma xiVal_pos : 0 < xiVal := by unfold xiVal qVal; norm_num
lemma qVal_div_rVal_lt_one : qVal / rVal < 1 := by rw [div_lt_one rVal_pos]; exact qVal_lt_rVal

lemma h1_cVal_gt_qVal : qVal < 2 * cVal * Real.sqrt (1 - cVal ^ 2) := by
  have h1 : qVal ^ 2 < (2 * cVal * Real.sqrt (1 - cVal ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by unfold cVal; norm_num)]; unfold qVal cVal; norm_num
  have hpos : 0 ≤ 2 * cVal * Real.sqrt (1 - cVal ^ 2) := by unfold cVal; positivity
  have hq : 0 ≤ qVal := by unfold qVal; norm_num
  nlinarith

section EscapeProof

variable {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)

noncomputable def aSeq (j : ℕ) : ℝ := ‖bSeq hn z j‖
noncomputable def ASeq (j : ℕ) : ℝ := ∑ i ∈ Finset.range (j + 1), aSeq hn z i
noncomputable def XSeq (j : ℕ) : ℝ := ‖CSeq hn z j‖
noncomputable def VSeq (l : ℕ) : ℝ := ∑ j ∈ Finset.range l, XSeq hn z j
noncomputable def deltaSeq (j : ℕ) : ℝ := XSeq hn z j - rVal * ASeq hn z j

noncomputable def etaSeq (j : ℕ) : ℝ :=
  (bSeq hn z j * star (CSeq hn z (j - 1))).re / XSeq hn z (j - 1) - rVal * aSeq hn z j

lemma aSeq_nonneg (j : ℕ) : 0 ≤ aSeq hn z j := norm_nonneg _
lemma XSeq_nonneg (j : ℕ) : 0 ≤ XSeq hn z j := norm_nonneg _
lemma aSeq_zero : aSeq hn z 0 = 1 := by simp [aSeq, bSeq_zero]
lemma ASeq_zero : ASeq hn z 0 = 1 := by simp [ASeq, aSeq_zero]
lemma XSeq_zero : XSeq hn z 0 = 1 := by simp [XSeq, CSeq_zero]
lemma aSeq_n : aSeq hn z n = 0 := by simp [aSeq, bSeq_n]
lemma ASeq_succ (j : ℕ) : ASeq hn z (j + 1) = ASeq hn z j + aSeq hn z (j + 1) := by
  simp [ASeq, Finset.sum_range_succ]

lemma XSeq_le_ASeq (j : ℕ) : XSeq hn z j ≤ ASeq hn z j := by
  unfold XSeq CSeq ASeq aSeq; exact norm_sum_le _ _

lemma ASeq_ge_one (j : ℕ) : 1 ≤ ASeq hn z j := by
  induction j with
  | zero => rw [ASeq_zero]
  | succ m ih => rw [ASeq_succ]; linarith [aSeq_nonneg hn z (m + 1)]

lemma ASeq_pos (j : ℕ) : 0 < ASeq hn z j := lt_of_lt_of_le zero_lt_one (ASeq_ge_one hn z j)

lemma norm_N1_le (hz0 : z ⟨0, hn⟩ = 1)
    (hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal)
    {l : ℕ} (hl1 : 1 ≤ l) (hln : l ≤ n) :
    ‖CSeq hn z (l - 1) - (l : ℂ) * bSeq hn z l‖ ≤ qVal * ASeq hn z (l - 1) := by
  rw [biro_N1 hn z hz0 l hl1]
  have h1 : ‖∑ j ∈ Finset.range l, bSeq hn z j * powerSum z (l - j)‖ ≤
      ∑ j ∈ Finset.range l, ‖bSeq hn z j * powerSum z (l - j)‖ := norm_sum_le _ _
  have h2 : ∑ j ∈ Finset.range l, ‖bSeq hn z j * powerSum z (l - j)‖ ≤
      ∑ j ∈ Finset.range l, aSeq hn z j * qVal := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have hjl : j < l := Finset.mem_range.1 hj
    exact mul_le_mul_of_nonneg_left (hS (l - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (aSeq_nonneg hn z j)
  have h3 : ∑ j ∈ Finset.range l, aSeq hn z j * qVal = qVal * ASeq hn z (l - 1) := by
    rw [← Finset.sum_mul, mul_comm]; unfold ASeq; rw [show l - 1 + 1 = l by omega]
  linarith

lemma norm_N2_le (hz0 : z ⟨0, hn⟩ = 1)
    (hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal)
    {l : ℕ} (hln : l ≤ n) :
    ‖2 * USeq hn z l - (l : ℂ) * CSeq hn z l‖ ≤ qVal * VSeq hn z l := by
  rw [biro_N2 hn z hz0 l]
  have h1 : ‖∑ j ∈ Finset.range l, CSeq hn z j * powerSum z (l - j)‖ ≤
      ∑ j ∈ Finset.range l, ‖CSeq hn z j * powerSum z (l - j)‖ := norm_sum_le _ _
  have h2 : ∑ j ∈ Finset.range l, ‖CSeq hn z j * powerSum z (l - j)‖ ≤
      ∑ j ∈ Finset.range l, XSeq hn z j * qVal := by
    refine Finset.sum_le_sum fun j hj => ?_
    rw [norm_mul]
    have hjl : j < l := Finset.mem_range.1 hj
    exact mul_le_mul_of_nonneg_left (hS (l - j) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)) (XSeq_nonneg hn z j)
  have h3 : ∑ j ∈ Finset.range l, XSeq hn z j * qVal = qVal * VSeq hn z l := by
    rw [← Finset.sum_mul, mul_comm]; rfl
  linarith

lemma XSeq_mul_ge_proj (j : ℕ) :
    XSeq hn z (j + 1) * XSeq hn z j ≥
      XSeq hn z j ^ 2 + (bSeq hn z (j + 1) * star (CSeq hn z j)).re := by
  have hre : (CSeq hn z (j + 1) * star (CSeq hn z j)).re ≤
      ‖CSeq hn z (j + 1) * star (CSeq hn z j)‖ := Complex.re_le_norm _
  rw [norm_mul, norm_star] at hre
  have hmul : CSeq hn z (j + 1) * star (CSeq hn z j) =
      CSeq hn z j * star (CSeq hn z j) + bSeq hn z (j + 1) * star (CSeq hn z j) := by
    rw [CSeq_succ, add_mul]
  rw [hmul, Complex.add_re] at hre
  have hself : (CSeq hn z j * star (CSeq hn z j)).re = XSeq hn z j ^ 2 := by
    have h1 := Complex.mul_conj (CSeq hn z j)
    have h2 : star (CSeq hn z j) = (starRingEnd ℂ) (CSeq hn z j) := rfl
    rw [h2, h1, Complex.ofReal_re, Complex.normSq_eq_norm_sq]; rfl
  rw [hself] at hre; exact hre

lemma complex_norm_sub_nat_sq (C b : ℂ) (l : ℕ) :
    ‖C - (l : ℂ) * b‖ ^ 2 = ‖C‖ ^ 2 + (l : ℝ) ^ 2 * ‖b‖ ^ 2 - 2 * (l : ℝ) * (b * star C).re := by
  have h1 : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [h1, h1, h1]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.natCast_re, Complex.natCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

lemma prefix_invariants (m : ℕ)
    (hpre : ∀ i, 1 ≤ i → i ≤ m →
      rVal * aSeq hn z i * XSeq hn z (i - 1) ≤ (bSeq hn z i * star (CSeq hn z (i - 1))).re) :
    ∀ j ≤ m,
      1 - rVal ≤ deltaSeq hn z j ∧
      0 < XSeq hn z j ∧
      qVal * ASeq hn z j < XSeq hn z j ∧
      (∀ i, 1 ≤ i → i ≤ j →
        0 ≤ etaSeq hn z i ∧
        XSeq hn z (i - 1) ≤ XSeq hn z i ∧
        etaSeq hn z i ≤ deltaSeq hn z i - deltaSeq hn z (i - 1)) := by
  intro j hjm
  induction j with
  | zero =>
    have hd0 : deltaSeq hn z 0 = 1 - rVal := by unfold deltaSeq; rw [XSeq_zero, ASeq_zero, mul_one]
    have hq1 : qVal < 1 := lt_trans qVal_lt_rVal rVal_lt_one
    refine ⟨by linarith, by rw [XSeq_zero]; norm_num, by rw [XSeq_zero, ASeq_zero, mul_one]; linarith, ?_⟩
    intro i hi1 hi0; omega
  | succ p ih =>
    obtain ⟨hd_p, hX_p, hq_p, hstep_p⟩ := ih (by omega)
    have hp1 : rVal * aSeq hn z (p + 1) * XSeq hn z p ≤
        (bSeq hn z (p + 1) * star (CSeq hn z p)).re := hpre (p + 1) (by omega) hjm
    have heta_nn : 0 ≤ etaSeq hn z (p + 1) := by
      unfold etaSeq; simp only [Nat.add_sub_cancel]; rw [sub_nonneg, le_div_iff₀ hX_p]; linarith
    have hproj := XSeq_mul_ge_proj hn z p
    have hX_diff : XSeq hn z (p + 1) - XSeq hn z p ≥ rVal * aSeq hn z (p + 1) + etaSeq hn z (p + 1) := by
      have hdiv : XSeq hn z (p + 1) ≥ XSeq hn z p + (bSeq hn z (p + 1) * star (CSeq hn z p)).re / XSeq hn z p := by
        rw [ge_iff_le, ← mul_le_mul_iff_left₀ hX_p, add_mul, div_mul_cancel₀ _ hX_p.ne']; linarith
      unfold etaSeq; simp only [Nat.add_sub_cancel]; linarith
    have hdel_step : etaSeq hn z (p + 1) ≤ deltaSeq hn z (p + 1) - deltaSeq hn z p := by
      unfold deltaSeq; rw [ASeq_succ]; linarith
    have hX_inc : XSeq hn z p ≤ XSeq hn z (p + 1) := by
      have hr_nn : 0 ≤ rVal * aSeq hn z (p + 1) := mul_nonneg rVal_pos.le (aSeq_nonneg hn z _)
      linarith
    have hd_succ : 1 - rVal ≤ deltaSeq hn z (p + 1) := by linarith
    have hq_succ : qVal * ASeq hn z (p + 1) < XSeq hn z (p + 1) := by
      have hA1 : 0 < ASeq hn z (p + 1) := ASeq_pos hn z (p + 1)
      have h1 : deltaSeq hn z (p + 1) = XSeq hn z (p + 1) - rVal * ASeq hn z (p + 1) := rfl
      have h2 : qVal * ASeq hn z (p + 1) < rVal * ASeq hn z (p + 1) := mul_lt_mul_of_pos_right qVal_lt_rVal hA1
      linarith [rVal_lt_one]
    refine ⟨hd_succ, lt_of_lt_of_le hX_p hX_inc, hq_succ, ?_⟩
    intro i hi1 hip
    by_cases hlt : i ≤ p
    · exact hstep_p i hi1 hlt
    · have hieq : i = p + 1 := by omega
      subst hieq; simpa only [Nat.add_sub_cancel] using ⟨heta_nn, hX_inc, hdel_step⟩

private lemma radial_base_bound {j : ℕ}
    (hXj1_pos : 0 < XSeq hn z (j - 1))
    (hN1j : ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ≤ qVal * ASeq hn z (j - 1)) :
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
      qVal ^ 2 * ASeq hn z (j - 1) ^ 2 - (1 / 2) * XSeq hn z (j - 1) ^ 2 +
        2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
  have hsq := complex_norm_sub_nat_sq (CSeq hn z (j - 1)) (bSeq hn z j) j
  have hN1sq : ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ^ 2 ≤ (qVal * ASeq hn z (j - 1)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hN1j 2
  have hproj_eq : (bSeq hn z j * star (CSeq hn z (j - 1))).re =
      XSeq hn z (j - 1) * (rVal * aSeq hn z j + etaSeq hn z j) := by
    unfold etaSeq; field_simp [hXj1_pos.ne']; ring
  rw [hproj_eq] at hsq
  change ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ^ 2 =
      XSeq hn z (j - 1) ^ 2 + (j : ℝ) ^ 2 * aSeq hn z j ^ 2 -
        2 * (j : ℝ) * (XSeq hn z (j - 1) * (rVal * aSeq hn z j + etaSeq hn z j)) at hsq
  have hsq_exp : ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 =
      (j : ℝ) ^ 2 * aSeq hn z j ^ 2 - 2 * (j : ℝ) * (XSeq hn z (j - 1) * (rVal * aSeq hn z j)) +
        (1 / 2) * XSeq hn z (j - 1) ^ 2 := by
    rw [sub_sq, mul_pow, mul_pow, rVal_sq]; ring
  have hcomm : 2 * (j : ℝ) * (XSeq hn z (j - 1) * (rVal * aSeq hn z j + etaSeq hn z j)) =
      2 * (j : ℝ) * (XSeq hn z (j - 1) * (rVal * aSeq hn z j)) +
        2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by ring
  rw [hcomm] at hsq; rw [hsq] at hN1sq; rw [hsq_exp]; rw [mul_pow] at hN1sq
  linear_combination hN1sq

lemma radial_R1_step {j : ℕ}
    (hXj1_pos : 0 < XSeq hn z (j - 1))
    (hdel_ge : 1 - rVal ≤ deltaSeq hn z (j - 1))
    (hN1j : ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ≤ qVal * ASeq hn z (j - 1)) :
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      2 * xiVal * XSeq hn z (j - 1) - 2 * qVal ^ 2 * (1 + rVal) * deltaSeq hn z (j - 1) +
        2 * (j : ℝ) * etaSeq hn z j := by
  have hrad := radial_base_bound hn z hXj1_pos hN1j
  have hA_eq : rVal * ASeq hn z (j - 1) = XSeq hn z (j - 1) - deltaSeq hn z (j - 1) := by
    unfold deltaSeq; ring
  have hA_sq : ASeq hn z (j - 1) ^ 2 = 2 * (XSeq hn z (j - 1) - deltaSeq hn z (j - 1)) ^ 2 := by
    have h1 := congrArg (· ^ 2) hA_eq; rw [mul_pow, rVal_sq] at h1; linarith
  have hdel_nn : 0 ≤ deltaSeq hn z (j - 1) := by linarith [rVal_lt_one]
  have hdel_ub : deltaSeq hn z (j - 1) ≤ (1 - rVal) * XSeq hn z (j - 1) := by
    unfold deltaSeq; have h1 := XSeq_le_ASeq hn z (j - 1); nlinarith [rVal_pos]
  have hA_bound : ASeq hn z (j - 1) ^ 2 ≤
      2 * XSeq hn z (j - 1) ^ 2 - 2 * (1 + rVal) * deltaSeq hn z (j - 1) * XSeq hn z (j - 1) := by
    rw [hA_sq]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hdel_nn (sub_nonpos.2 hdel_ub)]
  rw [div_le_iff₀ hXj1_pos]
  have hmul := mul_le_mul_of_nonneg_left hA_bound (sq_nonneg qVal)
  have hrhs : (2 * xiVal * XSeq hn z (j - 1) - 2 * qVal ^ 2 * (1 + rVal) * deltaSeq hn z (j - 1) +
      2 * (j : ℝ) * etaSeq hn z j) * XSeq hn z (j - 1) =
      qVal ^ 2 * (2 * XSeq hn z (j - 1) ^ 2 - 2 * (1 + rVal) * deltaSeq hn z (j - 1) * XSeq hn z (j - 1)) -
        (1 / 2) * XSeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
    unfold xiVal; ring
  rw [hrhs]; exact le_trans hrad (by linarith)

lemma radial_direct_step {j : ℕ}
    (hXj1_pos : 0 < XSeq hn z (j - 1))
    (hdel_ge : 1 - rVal ≤ deltaSeq hn z (j - 1))
    (hN1j : ‖CSeq hn z (j - 1) - (j : ℂ) * bSeq hn z j‖ ≤ qVal * ASeq hn z (j - 1)) :
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
      xiVal * ASeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j := by
  have hrad := radial_base_bound hn z hXj1_pos hN1j
  have hXge : rVal * ASeq hn z (j - 1) ≤ XSeq hn z (j - 1) := by unfold deltaSeq at hdel_ge; linarith [rVal_lt_one]
  have hX2 : (1 / 2) * ASeq hn z (j - 1) ^ 2 ≤ XSeq hn z (j - 1) ^ 2 := by
    have h1 : (rVal * ASeq hn z (j - 1)) ^ 2 ≤ XSeq hn z (j - 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg rVal_pos.le (ASeq_pos hn z _).le) hXge 2
    rw [mul_pow, rVal_sq] at h1; exact h1
  have hrhs : xiVal * ASeq hn z (j - 1) ^ 2 = qVal ^ 2 * ASeq hn z (j - 1) ^ 2 - (1 / 4) * ASeq hn z (j - 1) ^ 2 := by
    unfold xiVal; ring
  rw [hrhs]; exact le_trans hrad (by linarith)

end EscapeProof

end C42a
