module

public import TuranPowerSum.ComplexDiskBasics


@[expose] public section

namespace C42a

open scoped BigOperators

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

theorem hVal_bounds : cVal ≤ E.hVal ∧ E.hVal ≤ 1 ∧ 0 < ‖E.UC‖ := by
  have hind : ∀ j, 1 ≤ j → j ≤ E.k → cVal * VSeq hn z j ≤ ‖USeq hn z j‖ := by
    intro j hj1 hjk; induction j with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero =>
        change cVal * VSeq hn z 1 ≤ ‖USeq hn z 1‖; unfold USeq VSeq
        rw [Finset.sum_range_one, Finset.sum_range_one, CSeq_zero, XSeq_zero, norm_one, mul_one]
        unfold cVal; norm_num
      | succ q =>
        set m := q + 1
        have hih := ih (by omega) (by omega : m ≤ E.k)
        have hXm_pos : 0 < XSeq hn z m := E.hXpos m (by omega)
        have hVm_pos : 0 < VSeq hn z m := by
          unfold VSeq
          have hge := Finset.single_le_sum (fun i _ => XSeq_nonneg hn z i) (Finset.mem_range.2 (by omega : 0 < m))
          rw [XSeq_zero] at hge; linarith
        have hc_pos : 0 < cVal := by unfold cVal; norm_num
        have hN2 := norm_N2_le hn z E.hz0 E.hS (l := m) (by have := E.hk_le; omega)
        set w := USeq hn z m * star (CSeq hn z m)
        have huv : w.re ^ 2 + w.im ^ 2 = ‖USeq hn z m‖ ^ 2 * XSeq hn z m ^ 2 := by
          have h1 := complex_norm_sq w; rw [norm_mul, norm_star, mul_pow] at h1; exact h1.symm
        have hsq2 : ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 =
            4 * ‖USeq hn z m‖ ^ 2 + (m : ℝ) ^ 2 * XSeq hn z m ^ 2 - 4 * (m : ℝ) * w.re := by
          rw [complex_norm_sq, complex_norm_sq]; change _ = 4 * _ + (m : ℝ) ^ 2 * ‖CSeq hn z m‖ ^ 2 - _; rw [complex_norm_sq]
          dsimp only [w]
          simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.re_ofNat, Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
        have hN2sq : ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 ≤ (qVal * VSeq hn z m) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hN2 2
        have hwre_pos : 0 < w.re := by
          by_contra hle; push Not at hle
          have h4m : 4 * (m : ℝ) * w.re ≤ 0 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have h4U : 4 * (cVal * VSeq hn z m) ^ 2 ≤ 4 * ‖USeq hn z m‖ ^ 2 := by
            have := pow_le_pow_left₀ (mul_nonneg hc_pos.le hVm_pos.le) hih 2; linarith
          have hq_lt : qVal ^ 2 < 4 * cVal ^ 2 := by unfold qVal cVal; norm_num
          nlinarith [mul_lt_mul_of_pos_right hq_lt (sq_pos_of_pos hVm_pos), show 0 ≤ (m : ℝ) ^ 2 * XSeq hn z m ^ 2 by positivity]
        have hwre_ge : cVal * ‖USeq hn z m‖ * XSeq hn z m ≤ w.re := by
          by_contra hlt; push Not at hlt
          have hre2 : w.re ^ 2 < (cVal * ‖USeq hn z m‖ * XSeq hn z m) ^ 2 := sq_lt_sq' (by linarith) hlt
          have him2 : (1 - cVal ^ 2) * (‖USeq hn z m‖ ^ 2 * XSeq hn z m ^ 2) < w.im ^ 2 := by
            have : (cVal * ‖USeq hn z m‖ * XSeq hn z m) ^ 2 = cVal ^ 2 * (‖USeq hn z m‖ ^ 2 * XSeq hn z m ^ 2) := by ring
            linarith
          have halg : ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 * XSeq hn z m ^ 2 =
              ((m : ℝ) * XSeq hn z m ^ 2 - 2 * w.re) ^ 2 + 4 * w.im ^ 2 := by rw [hsq2]; nlinarith
          have hgt : 4 * (1 - cVal ^ 2) * (‖USeq hn z m‖ ^ 2 * XSeq hn z m ^ 2) <
              ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 * XSeq hn z m ^ 2 := by
            nlinarith [sq_nonneg ((m : ℝ) * XSeq hn z m ^ 2 - 2 * w.re)]
          have hgt2 : 4 * (1 - cVal ^ 2) * ‖USeq hn z m‖ ^ 2 < ‖2 * USeq hn z m - (m : ℂ) * CSeq hn z m‖ ^ 2 :=
            lt_of_mul_lt_mul_right (by linarith) (sq_pos_of_pos hXm_pos).le
          have hU2 := pow_le_pow_left₀ (mul_nonneg hc_pos.le hVm_pos.le) hih 2
          have h1c : 0 ≤ 4 * (1 - cVal ^ 2) := by unfold cVal; norm_num
          have hlb : 4 * cVal ^ 2 * (1 - cVal ^ 2) * VSeq hn z m ^ 2 < (qVal * VSeq hn z m) ^ 2 := by
            have := mul_le_mul_of_nonneg_left hU2 h1c; nlinarith
          have hH1_sq : qVal ^ 2 < 4 * cVal ^ 2 * (1 - cVal ^ 2) := by
            have h1 := pow_lt_pow_left₀ h1_cVal_gt_qVal (by unfold qVal; norm_num) (by norm_num : 2 ≠ 0)
            rw [mul_pow, mul_pow, Real.sq_sqrt (by unfold cVal; norm_num)] at h1; linarith
          nlinarith [mul_lt_mul_of_pos_right hH1_sq (sq_pos_of_pos hVm_pos)]
        have hU_succ : USeq hn z (m + 1) = USeq hn z m + CSeq hn z m := by unfold USeq; rw [Finset.sum_range_succ]
        have hV_succ : VSeq hn z (m + 1) = VSeq hn z m + XSeq hn z m := by unfold VSeq; rw [Finset.sum_range_succ]
        have hadd_sq : ‖USeq hn z m + CSeq hn z m‖ ^ 2 = ‖USeq hn z m‖ ^ 2 + XSeq hn z m ^ 2 + 2 * w.re := by
          rw [complex_norm_sq, complex_norm_sq]; change _ = _ + ‖CSeq hn z m‖ ^ 2 + _; rw [complex_norm_sq]
          dsimp only [w]; simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im]; ring
        have hsq_ge : (cVal * (VSeq hn z m + XSeq hn z m)) ^ 2 ≤ ‖USeq hn z (m + 1)‖ ^ 2 := by
          rw [hU_succ, hadd_sq]
          have h1 := pow_le_pow_left₀ (mul_nonneg hc_pos.le hVm_pos.le) hih 2
          have h2 : cVal ^ 2 * XSeq hn z m ^ 2 ≤ XSeq hn z m ^ 2 := by
            have : cVal ^ 2 ≤ 1 := by unfold cVal; norm_num
            nlinarith [sq_nonneg (XSeq hn z m)]
          have h3 : cVal ^ 2 * VSeq hn z m * XSeq hn z m ≤ cVal * ‖USeq hn z m‖ * XSeq hn z m := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih hc_pos.le) hXm_pos.le; linarith
          nlinarith
        rw [hV_succ]; exact le_of_sq_le_sq hsq_ge (norm_nonneg _)
  have hcV := hind E.k (by have := E.hk2; omega) le_rfl
  have hU_pos : 0 < ‖E.UC‖ := lt_of_lt_of_le (mul_pos (by unfold cVal; norm_num) E.V_pos) hcV
  have hU_le : ‖E.UC‖ ≤ E.V := by unfold UC USeq V VSeq XSeq; exact norm_sum_le _ _
  refine ⟨?_, ?_, hU_pos⟩
  · unfold hVal; rw [le_div_iff₀ E.V_pos]; exact hcV
  · unfold hVal; rw [div_le_one E.V_pos]; exact hU_le

lemma norm_uC : ‖E.uC‖ = 1 := by
  unfold uC; have hU := E.hVal_bounds.2.2
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le, div_self hU.ne']

lemma norm_yC : ‖E.yC‖ = 1 := by unfold yC; rw [norm_mul, E.norm_xC, norm_star, E.norm_uC, mul_one]

lemma norm_mC_le : ‖E.mC‖ ≤ qVal := by
  unfold mC; rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg E.V_pos.le, one_div]
  have hsum : ‖∑ j ∈ Finset.range E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j)‖ ≤ E.V * qVal := by
    calc ‖∑ j ∈ Finset.range E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j)‖
        ≤ ∑ j ∈ Finset.range E.k, ‖(XSeq hn z j : ℂ) * powerSum z (E.k - j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range E.k, XSeq hn z j * qVal := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (XSeq_nonneg hn z j)]
          have hjk := Finset.mem_range.1 hj
          exact mul_le_mul_of_nonneg_left (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩))
            (XSeq_nonneg hn z j)
      _ = E.V * qVal := by rw [← Finset.sum_mul]; rfl
  have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 E.V_pos.le)
  rwa [inv_mul_cancel_left₀ E.V_pos.ne'] at h1

theorem disk2_containment :
    ‖E.w0C‖ ≤ qVal ∧ ‖E.mC - E.c2C‖ ≤ Real.sqrt ((1 - E.hVal ^ 2) * (qVal ^ 2 - ‖E.w0C‖ ^ 2)) := by
  have hU_pos := E.hVal_bounds.2.2
  have hU_ne : (‖E.UC‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hU_pos.ne'
  have hV_ne : (E.V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.V_pos.ne'
  have hA_ne : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
  have hX_ne : (E.X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.X_pos.ne'
  have hk_ne : (E.k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := E.hk2; omega)
  have hv_ne : (E.v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.v_pos.ne'
  have hr_ne : (rVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 rVal_pos.ne'
  have hw0_eq : E.w0C = (star E.uC / (E.V : ℂ)) * ∑ j ∈ Finset.range E.k, CSeq hn z j * powerSum z (E.k - j) := by
    rw [← biro_N2 hn z E.hz0 E.k]
    have hCk : CSeq hn z E.k = CSeq hn z (E.k - 1) + bSeq hn z E.k := by
      have hk : E.k = (E.k - 1) + 1 := by have := E.hk2; omega
      conv_lhs => rw [hk, CSeq_succ, ← hk]
    have hCk1 : CSeq hn z (E.k - 1) = (E.X : ℂ) * E.xC := by unfold xC; field_simp [hX_ne]
    have hkbk : (E.k : ℂ) * bSeq hn z E.k = (E.A : ℂ) * ((E.s : ℂ) - (rVal : ℂ) * E.muC) * E.xC := by
      have hrd : (rVal : ℂ) * E.muC * E.xC = E.dC := by
        unfold muC; rw [mul_div_cancel₀ _ hr_ne, mul_assoc, complex_unit_star_mul E.norm_xC, mul_one]
      have hAd : (E.A : ℂ) * E.dC = CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k := by unfold dC; field_simp [hA_ne]
      have hAs : (E.A : ℂ) * (E.s : ℂ) = (E.X : ℂ) := by exact_mod_cast (by rw [mul_comm, ← E.X_eq_sA] : E.A * E.s = E.X)
      calc (E.k : ℂ) * bSeq hn z E.k = CSeq hn z (E.k - 1) - (E.A : ℂ) * E.dC := by linear_combination hAd
        _ = (E.X : ℂ) * E.xC - (E.A : ℂ) * ((rVal : ℂ) * E.muC * E.xC) := by rw [hCk1, hrd]
        _ = (E.A : ℂ) * ((E.s : ℂ) - (rVal : ℂ) * E.muC) * E.xC := by rw [← hAs]; ring
    have hUstar : star E.uC * E.UC = ((‖E.UC‖ : ℝ) : ℂ) := by
      unfold uC; rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div]
      have hself : (starRingEnd ℂ) E.UC * E.UC = ((‖E.UC‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hself]; push_cast; field_simp [hU_ne]
    have hV_eq : (E.V : ℂ) = (E.k : ℂ) * (E.A : ℂ) * (E.v : ℂ) := by
      exact_mod_cast (by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm : E.V = (E.k : ℝ) * E.A * E.v)
    have hRV : (E.RVal : ℂ) * (E.V : ℂ) = (E.k : ℂ) * (E.X : ℂ) := by
      exact_mod_cast (by unfold RVal v; rw [E.X_eq_sA]; field_simp [E.A_pos.ne', E.kR_pos.ne', E.V_pos.ne'] : E.RVal * E.V = (E.k : ℝ) * E.X)
    have hhV : (E.hVal : ℂ) * (E.V : ℂ) = (‖E.UC‖ : ℂ) := by
      exact_mod_cast (by unfold hVal; exact div_mul_cancel₀ _ E.V_pos.ne' : E.hVal * E.V = ‖E.UC‖)
    have hxu : star E.uC * E.xC = E.yC := by unfold yC; ring
    have h2UC : 2 * E.UC - (E.k : ℂ) * CSeq hn z E.k =
        2 * E.UC - (E.k : ℂ) * ((E.X : ℂ) * E.xC) - (E.A : ℂ) * ((E.s : ℂ) - (rVal : ℂ) * E.muC) * E.xC := by
      rw [hCk, mul_add, hCk1, hkbk]; ring
    change E.w0C = (star E.uC / (E.V : ℂ)) * (2 * E.UC - (E.k : ℂ) * CSeq hn z E.k)
    rw [h2UC]
    have hstep1 : (star E.uC / (E.V : ℂ)) *
        (2 * E.UC - (E.k : ℂ) * ((E.X : ℂ) * E.xC) - (E.A : ℂ) * ((E.s : ℂ) - (rVal : ℂ) * E.muC) * E.xC) =
        (2 * (star E.uC * E.UC) - (E.k : ℂ) * (E.X : ℂ) * (star E.uC * E.xC) -
          (E.A : ℂ) * ((E.s : ℂ) - (rVal : ℂ) * E.muC) * (star E.uC * E.xC)) / (E.V : ℂ) := by ring
    rw [hstep1, hUstar, hxu, ← hhV, ← hRV]; unfold w0C; rw [hV_eq]; field_simp [hA_ne, hk_ne, hv_ne]
  let w : ℕ → ℝ := fun j => XSeq hn z j / E.V
  let D : ℕ → ℂ := fun j => star E.uC * CSeq hn z j / (XSeq hn z j : ℂ)
  have hw_nn : ∀ j ∈ Finset.range E.k, 0 ≤ w j := fun j _ => div_nonneg (XSeq_nonneg hn z j) E.V_pos.le
  have hw_sum : ∑ j ∈ Finset.range E.k, w j = 1 := by
    dsimp only [w]; simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]; exact div_self E.V_pos.ne'
  have hD_norm : ∀ j ∈ Finset.range E.k, ‖D j‖ = 1 := fun j hj => by
    have hXj := E.hXpos j (Finset.mem_range.1 hj)
    dsimp only [D]; rw [norm_div, norm_mul, norm_star, E.norm_uC, one_mul, Complex.norm_real, Real.norm_of_nonneg hXj.le]
    exact div_self hXj.ne'
  have hD_mean : ∑ j ∈ Finset.range E.k, (w j : ℂ) * D j = (E.hVal : ℂ) := by
    have hterm : ∀ j ∈ Finset.range E.k, (w j : ℂ) * D j = (star E.uC / (E.V : ℂ)) * CSeq hn z j := fun j hj => by
      have hXj : (XSeq hn z j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (E.hXpos j (Finset.mem_range.1 hj)).ne'
      dsimp only [w, D]; push_cast; field_simp [hV_ne, hXj]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; change (star E.uC / (E.V : ℂ)) * E.UC = (E.hVal : ℂ)
    have hUstar : star E.uC * E.UC = ((‖E.UC‖ : ℝ) : ℂ) := by
      unfold uC; rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div]
      have hself : (starRingEnd ℂ) E.UC * E.UC = ((‖E.UC‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hself]; push_cast; field_simp [hU_ne]
    rw [div_mul_eq_mul_div, hUstar]; unfold hVal; push_cast; rfl
  have hm_eq : E.mC = ∑ j ∈ Finset.range E.k, (w j : ℂ) * powerSum z (E.k - j) := by
    unfold mC; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by dsimp only [w]; push_cast; ring
  have hw0_avg : E.w0C = ∑ j ∈ Finset.range E.k, (w j : ℂ) * D j * powerSum z (E.k - j) := by
    rw [hw0_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
    have hXj : (XSeq hn z j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (E.hXpos j (Finset.mem_range.1 hj)).ne'
    dsimp only [w, D]; push_cast; field_simp [hV_ne, hXj]
  have hw0_le : ‖E.w0C‖ ≤ qVal := by
    rw [hw0_avg]
    calc ‖∑ j ∈ Finset.range E.k, (w j : ℂ) * D j * powerSum z (E.k - j)‖
        ≤ ∑ j ∈ Finset.range E.k, ‖(w j : ℂ) * D j * powerSum z (E.k - j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range E.k, w j * qVal := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nn j hj), hD_norm j hj, mul_one]
          have hjk := Finset.mem_range.1 hj
          exact mul_le_mul_of_nonneg_left (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩)) (hw_nn j hj)
      _ = qVal := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hdiff_eq : E.w0C - (E.hVal : ℂ) * E.mC =
      ∑ j ∈ Finset.range E.k, (w j : ℂ) * (D j - (E.hVal : ℂ)) * (powerSum z (E.k - j) - E.mC) := by
    have hexp : ∑ j ∈ Finset.range E.k, (w j : ℂ) * (D j - (E.hVal : ℂ)) * (powerSum z (E.k - j) - E.mC) =
        (∑ j ∈ Finset.range E.k, (w j : ℂ) * D j * powerSum z (E.k - j)) -
          (E.hVal : ℂ) * (∑ j ∈ Finset.range E.k, (w j : ℂ) * powerSum z (E.k - j)) -
          ((∑ j ∈ Finset.range E.k, (w j : ℂ) * D j) - (E.hVal : ℂ) * ((∑ j ∈ Finset.range E.k, w j : ℝ) : ℂ)) * E.mC := by
      have h1 : (∑ j ∈ Finset.range E.k, (w j : ℂ) * (D j - (E.hVal : ℂ)) * (powerSum z (E.k - j) - E.mC)) =
          ∑ j ∈ Finset.range E.k, ((w j : ℂ) * D j * powerSum z (E.k - j) -
            (E.hVal : ℂ) * ((w j : ℂ) * powerSum z (E.k - j)) -
            ((w j : ℂ) * D j * E.mC - (E.hVal : ℂ) * (w j : ℂ) * E.mC)) := Finset.sum_congr rfl fun j _ => by ring
      rw [h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, Complex.ofReal_sum]; ring
    rw [hexp, ← hw0_avg, ← hm_eq, hD_mean, hw_sum]; simp
  have hcs := complex_weighted_cs_sq (Finset.range E.k) w (fun j => D j - (E.hVal : ℂ))
    (fun j => powerSum z (E.k - j) - E.mC) hw_nn
  rw [← hdiff_eq] at hcs
  have hvarD : ∑ j ∈ Finset.range E.k, w j * ‖D j - (E.hVal : ℂ)‖ ^ 2 = 1 - E.hVal ^ 2 := by
    rw [complex_variance_eq (Finset.range E.k) w D (E.hVal : ℂ) (by rw [hw_sum]; simpa using hD_mean)]
    have hD2 : ∑ j ∈ Finset.range E.k, w j * ‖D j‖ ^ 2 = 1 :=
      (Finset.sum_congr rfl fun j hj => by rw [hD_norm j hj]; ring).trans hw_sum
    rw [hD2, hw_sum, one_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ E.hVal from div_nonneg (norm_nonneg _) E.V_pos.le)]
  have hvarS : ∑ j ∈ Finset.range E.k, w j * ‖powerSum z (E.k - j) - E.mC‖ ^ 2 ≤ qVal ^ 2 - ‖E.mC‖ ^ 2 := by
    rw [complex_variance_eq (Finset.range E.k) w (fun j => powerSum z (E.k - j)) E.mC
      (by rw [hw_sum]; simpa using hm_eq.symm), hw_sum, one_mul]
    have hS2 : ∑ j ∈ Finset.range E.k, w j * ‖powerSum z (E.k - j)‖ ^ 2 ≤ qVal ^ 2 := by
      calc ∑ j ∈ Finset.range E.k, w j * ‖powerSum z (E.k - j)‖ ^ 2
          ≤ ∑ j ∈ Finset.range E.k, w j * qVal ^ 2 := Finset.sum_le_sum fun j hj => by
              have hjk := Finset.mem_range.1 hj
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩)) 2) (hw_nn j hj)
        _ = qVal ^ 2 := by rw [← Finset.sum_mul, hw_sum, one_mul]
    linarith
  have h1h_nn : 0 ≤ 1 - E.hVal ^ 2 := by
    have h0 : 0 ≤ E.hVal := div_nonneg (norm_nonneg _) E.V_pos.le
    have := E.hVal_bounds.2.1; nlinarith
  have hw0_m_sq : ‖E.w0C - (E.hVal : ℂ) * E.mC‖ ^ 2 ≤ (1 - E.hVal ^ 2) * (qVal ^ 2 - ‖E.mC‖ ^ 2) := by
    rw [hvarD] at hcs; exact le_trans hcs (mul_le_mul_of_nonneg_left hvarS h1h_nn)
  have hswap : ‖E.mC - E.c2C‖ ^ 2 - (1 - E.hVal ^ 2) * (qVal ^ 2 - ‖E.w0C‖ ^ 2) =
      ‖E.w0C - (E.hVal : ℂ) * E.mC‖ ^ 2 - (1 - E.hVal ^ 2) * (qVal ^ 2 - ‖E.mC‖ ^ 2) := by
    unfold c2C; rw [complex_norm_sq, complex_norm_sq, complex_norm_sq, complex_norm_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hm_c2_sq : ‖E.mC - E.c2C‖ ^ 2 ≤ (1 - E.hVal ^ 2) * (qVal ^ 2 - ‖E.w0C‖ ^ 2) := by linarith
  have hrhs_nn := mul_nonneg h1h_nn (by linarith [pow_le_pow_left₀ (norm_nonneg _) hw0_le 2] : 0 ≤ qVal ^ 2 - ‖E.w0C‖ ^ 2)
  exact ⟨hw0_le, (Real.le_sqrt (norm_nonneg _) hrhs_nn).2 hm_c2_sq⟩

end EscapeData

end C42a
