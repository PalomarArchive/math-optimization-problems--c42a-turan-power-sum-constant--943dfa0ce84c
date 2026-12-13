module

public import TuranPowerSum.Disk2Containment
public import TuranPowerSum.CoverCertOps


@[expose] public section

namespace C42a

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

lemma tIv_mem_of_num {tLoNum tHiNum : Int} (ht_lo : (tLoNum : ℝ) / 1000000 ≤ E.t)
    (ht_hi : E.t ≤ (tHiNum : ℝ) / 1000000) :
    (⟨floorDiv (tLoNum * SC) 1000000, ceilDiv (tHiNum * SC) 1000000⟩ : Iv).Mem E.t := by
  have hS := SReal_pos
  constructor
  · have hf := floorDiv_le_div (tLoNum * SC) 1000000 (by norm_num)
    push_cast at hf
    calc (floorDiv (tLoNum * SC) 1000000 : ℝ) / SReal
        ≤ (tLoNum : ℝ) * SReal / 1000000 / SReal := div_le_div_of_nonneg_right hf hS.le
      _ = (tLoNum : ℝ) / 1000000 := by field_simp [hS.ne']
      _ ≤ E.t := ht_lo
  · have hc := div_le_ceilDiv (tHiNum * SC) 1000000 (by norm_num)
    push_cast at hc
    calc E.t ≤ (tHiNum : ℝ) / 1000000 := ht_hi
      _ = (tHiNum : ℝ) * SReal / 1000000 / SReal := by field_simp [hS.ne']
      _ ≤ (ceilDiv (tHiNum * SC) 1000000 : ℝ) / SReal := div_le_div_of_nonneg_right hc hS.le

theorem inner_arc_of_checkOuterArc {tLoNum tHiNum iHi vLo vHi : Int}
    (hok : checkOuterArc tLoNum tHiNum iHi vLo vHi = true)
    (ht_lo : (tLoNum : ℝ) / 1000000 ≤ E.t) (ht_hi : E.t ≤ (tHiNum : ℝ) / 1000000)
    (hi_le : 1 / (E.k : ℝ) ≤ (iHi : ℝ) / SReal)
    (hv_pos : 0 < vLo) (hv_lo : (vLo : ℝ) / SReal ≤ E.v) (hv_hi : E.v ≤ (vHi : ℝ) / SReal) :
    -(44 / 100 : ℝ) ≤ E.yC.im ∧ E.yC.im ≤ 44 / 100 ∧ E.yC.re = Real.sqrt (1 - E.yC.im ^ 2) := by
  have hy_norm : E.yC.re ^ 2 + E.yC.im ^ 2 = 1 := by
    have h2 := complex_norm_sq E.yC; rw [E.norm_yC, one_pow] at h2; exact h2.symm
  have hyre_gt : (9 / 10 : ℝ) < E.yC.re := by
    by_contra hle; push Not at hle
    have hbase_sq : (19 / 100 : ℝ) * E.RVal ^ 2 ≤ ‖(2 * E.hVal : ℂ) - (E.RVal : ℂ) * E.yC‖ ^ 2 := by
      have hnorm : ‖(2 * E.hVal : ℂ) - (E.RVal : ℂ) * E.yC‖ ^ 2 =
          (2 * E.hVal - E.RVal * E.yC.re) ^ 2 + E.RVal ^ 2 * (1 - E.yC.re ^ 2) := by
        rw [complex_norm_sq]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
        have him2 : E.yC.im ^ 2 = 1 - E.yC.re ^ 2 := by linarith
        nlinarith [him2]
      rw [hnorm]
      have hR_pos : 0 < E.RVal := div_pos E.s_pos E.v_pos
      have hh_pos : 0 < E.hVal := lt_of_lt_of_le (by unfold cVal; norm_num) E.hVal_bounds.1
      by_cases hy0 : E.yC.re ≤ 0
      · have h1 : (E.RVal * E.yC.re) ^ 2 ≤ (2 * E.hVal - E.RVal * E.yC.re) ^ 2 := by
          have : 0 ≤ -(E.RVal * E.yC.re) := by nlinarith
          nlinarith
        nlinarith [sq_nonneg E.RVal]
      · push Not at hy0
        have h1 : (19 / 100 : ℝ) ≤ 1 - E.yC.re ^ 2 := by nlinarith
        nlinarith [sq_nonneg (2 * E.hVal - E.RVal * E.yC.re), sq_nonneg E.RVal]
    unfold checkOuterArc at hok; dsimp only at hok
    have hmargin := of_decide_eq_true hok
    have ht_mem := E.tIv_mem_of_num ht_lo ht_hi
    set tIv : Iv := ⟨floorDiv (tLoNum * SC) 1000000, ceilDiv (tHiNum * SC) 1000000⟩
    have hs_mem : (ivAdd rIv tIv).Mem E.s := by rw [E.s_eq]; exact ivAdd_mem rIv_mem ht_mem
    have hR_mem : (ivDivPos (ivAdd rIv tIv) ⟨vLo, vHi⟩).Mem E.RVal := ivDivPos_mem hs_mem ⟨hv_lo, hv_hi⟩ hv_pos
    have h19 : (ivConst 19 100).Mem ((19 : ℝ) / 100) := by simpa using ivConst_mem 19 100 (by norm_num)
    have hbaseSq_mem : (ivMul (ivConst 19 100) (ivSq (ivDivPos (ivAdd rIv tIv) ⟨vLo, vHi⟩))).Mem
        ((19 / 100 : ℝ) * E.RVal ^ 2) := by
      rw [show E.RVal ^ 2 = E.RVal * E.RVal from sq E.RVal]; exact ivMul_mem h19 (ivSq_mem hR_mem)
    set baseSqLo := (ivMul (ivConst 19 100) (ivSq (ivDivPos (ivAdd rIv tIv) ⟨vLo, vHi⟩))).lo
    have hbaseLo_le : (isqrtFloor (baseSqLo * SC) : ℝ) / SReal ≤ ‖(2 * E.hVal : ℂ) - (E.RVal : ℂ) * E.yC‖ := by
      by_cases hb0 : 0 ≤ baseSqLo
      · have hnn : 0 ≤ baseSqLo * SC := by unfold SC; nlinarith
        have hflR : (isqrtFloor (baseSqLo * SC) : ℝ) * (isqrtFloor (baseSqLo * SC) : ℝ) ≤ (baseSqLo : ℝ) * SReal := by
          exact_mod_cast isqrtFloor_sq_le (baseSqLo * SC) hnn
        have hsq : ((isqrtFloor (baseSqLo * SC) : ℝ) / SReal) ^ 2 ≤ ‖(2 * E.hVal : ℂ) - (E.RVal : ℂ) * E.yC‖ ^ 2 := by
          calc ((isqrtFloor (baseSqLo * SC) : ℝ) / SReal) ^ 2
              = ((isqrtFloor (baseSqLo * SC) : ℝ) * (isqrtFloor (baseSqLo * SC) : ℝ)) / (SReal * SReal) := by ring
            _ ≤ ((baseSqLo : ℝ) * SReal) / (SReal * SReal) := div_le_div_of_nonneg_right hflR (mul_nonneg SReal_pos.le SReal_pos.le)
            _ = (baseSqLo : ℝ) / SReal := by field_simp [SReal_pos.ne']
            _ ≤ (19 / 100 : ℝ) * E.RVal ^ 2 := hbaseSq_mem.1
            _ ≤ ‖(2 * E.hVal : ℂ) - (E.RVal : ℂ) * E.yC‖ ^ 2 := hbase_sq
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      · have hzero : isqrtFloor (baseSqLo * SC) = 0 := by
          unfold isqrtFloor
          have hle : ¬ (0 < baseSqLo * SC) := by unfold SC; omega
          simp [hle]
        rw [hzero]; simp only [Int.cast_zero, zero_div]; exact norm_nonneg _
    have hshift_norm : ‖(E.yC / ((E.k : ℂ) * (E.v : ℂ))) * ((E.s : ℂ) - (rVal : ℂ) * E.muC)‖ ≤
        ((ivDivPos (ivMul (ivPt iHi) (ivAdd (ivAdd rIv tIv) qIv)) (ivPt vLo)).hi : ℝ) / SReal := by
      have hrmu_norm : ‖(rVal : ℂ) * E.muC‖ ≤ qVal := by
        unfold muC; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 rVal_pos.ne'), norm_mul, norm_star, E.norm_xC, mul_one]
        exact E.norm_dC_le
      have hsr_le : ‖(E.s : ℂ) - (rVal : ℂ) * E.muC‖ ≤ E.s + qVal := by
        calc ‖(E.s : ℂ) - (rVal : ℂ) * E.muC‖ ≤ ‖(E.s : ℂ)‖ + ‖(rVal : ℂ) * E.muC‖ := norm_sub_le _ _
          _ ≤ E.s + qVal := by rw [Complex.norm_real, Real.norm_of_nonneg E.s_pos.le]; linarith
      have hnorm_eq : ‖(E.yC / ((E.k : ℂ) * (E.v : ℂ))) * ((E.s : ℂ) - (rVal : ℂ) * E.muC)‖ =
          (1 / (E.k : ℝ)) * ‖(E.s : ℂ) - (rVal : ℂ) * E.muC‖ / E.v := by
        rw [norm_mul, norm_div, E.norm_yC, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg E.v_pos.le]; ring
      rw [hnorm_eq]
      have hnum := mul_le_mul hi_le hsr_le (norm_nonneg _) (le_trans (by positivity [E.kR_pos]) hi_le)
      have hvLo_posR : (0 : ℝ) < (vLo : ℝ) / SReal := div_pos (by exact_mod_cast hv_pos) SReal_pos
      have hdiv : (1 / (E.k : ℝ)) * ‖(E.s : ℂ) - (rVal : ℂ) * E.muC‖ / E.v ≤
          (((iHi : ℝ) / SReal) * (E.s + qVal)) / ((vLo : ℝ) / SReal) := by
        calc _ ≤ (((iHi : ℝ) / SReal) * (E.s + qVal)) / E.v := div_le_div_of_nonneg_right hnum E.v_pos.le
          _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (le_trans (by positivity [E.kR_pos]) hi_le)
              (by linarith [E.s_pos, show (0 : ℝ) ≤ qVal by unfold qVal; norm_num])) hvLo_posR hv_lo
      exact le_trans hdiv (ivDivPos_mem (ivMul_mem (ivPt_mem iHi) (ivAdd_mem hs_mem qIv_mem)) (ivPt_mem vLo) hv_pos).2
    have htri : ‖(2 * E.hVal : ℂ) - (E.RVal : ℂ) * E.yC‖ -
        ‖(E.yC / ((E.k : ℂ) * (E.v : ℂ))) * ((E.s : ℂ) - (rVal : ℂ) * E.muC)‖ ≤ ‖E.w0C‖ := norm_sub_norm_le _ _
    have hmR : (0 : ℝ) < ((isqrtFloor (baseSqLo * SC) -
        (ivDivPos (ivMul (ivPt iHi) (ivAdd (ivAdd rIv tIv) qIv)) (ivPt vLo)).hi - qIv.hi : Int) : ℝ) / SReal :=
      div_pos (by exact_mod_cast hmargin) SReal_pos
    simp only [Int.cast_sub, sub_div] at hmR
    linarith [hbaseLo_le, hshift_norm, htri, le_trans E.disk2_containment.1 qIv_mem.2]
  have him2_lt : E.yC.im ^ 2 ≤ (44 / 100 : ℝ) ^ 2 := by nlinarith
  have him_abs : |E.yC.im| ≤ 44 / 100 := by
    have := Real.sqrt_le_sqrt him2_lt; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by norm_num)] at this
  refine ⟨(abs_le.1 him_abs).1, (abs_le.1 him_abs).2, ?_⟩
  have hre2 : E.yC.re ^ 2 = 1 - E.yC.im ^ 2 := by linarith
  rw [← hre2, Real.sqrt_sq (by linarith)]

end EscapeData

theorem rule2_no_common_point {m c1 c2 : ℂ} {B K r2 : ℝ} (hK_nn : 0 ≤ K)
    (hS1 : ‖m - c1‖ ≤ B + K * Real.sqrt (qVal ^ 2 - ‖m‖ ^ 2)) (hS2 : ‖m - c2‖ ≤ r2) :
    ‖c1 - c2‖ - r2 - B - K * Real.sqrt (max 0 (qVal ^ 2 - (max 0 (‖c2‖ - r2)) ^ 2)) ≤ 0 := by
  have hm_lb : max 0 (‖c2‖ - r2) ≤ ‖m‖ := by
    apply max_le (norm_nonneg _); have htri := norm_sub_norm_le c2 m; rw [norm_sub_rev] at htri; linarith
  have hsq_le := pow_le_pow_left₀ (le_max_left _ _) hm_lb 2
  have hsqrt_le := Real.sqrt_le_sqrt
    (le_trans (by linarith : qVal ^ 2 - ‖m‖ ^ 2 ≤ qVal ^ 2 - (max 0 (‖c2‖ - r2)) ^ 2) (le_max_right (0 : ℝ) _))
  have hdist : ‖c1 - c2‖ ≤ ‖m - c1‖ + ‖m - c2‖ := by
    rw [show c1 - c2 = (c1 - m) + (m - c2) by ring]
    have := norm_add_le (c1 - m) (m - c2); rwa [norm_sub_rev] at this
  have := mul_le_mul_of_nonneg_left hsqrt_le hK_nn; linarith

theorem rule3_no_common_point {m c1 c2 e m0 : ℂ} {B K r2 : ℝ}
    (hm_le : ‖m‖ ≤ qVal) (hK_nn : 0 ≤ K)
    (hS1 : ‖m - c1‖ ≤ B + K * Real.sqrt (qVal ^ 2 - ‖m‖ ^ 2)) (hS2 : ‖m - c2‖ ≤ r2)
    (he : ‖e‖ = 1) (hm0_lt : ‖m0‖ < qVal) :
    let s0 := Real.sqrt (qVal ^ 2 - ‖m0‖ ^ 2)
    let w := e - ((K / s0 : ℝ) : ℂ) * m0
    (c1 * star e).re - (c2 * star w).re - (K / s0) * qVal ^ 2 - r2 * ‖w‖ - B ≤ 0 := by
  intro s0 w
  have hs02_pos : 0 < qVal ^ 2 - ‖m0‖ ^ 2 := by
    have := pow_lt_pow_left₀ hm0_lt (norm_nonneg _) (by norm_num : 2 ≠ 0); linarith
  have hs0_pos : 0 < s0 := Real.sqrt_pos.2 hs02_pos
  have hm2_nn : 0 ≤ qVal ^ 2 - ‖m‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hm_le 2; linarith
  have hcs3d : (m * star m0).re + s0 * Real.sqrt (qVal ^ 2 - ‖m‖ ^ 2) ≤ qVal ^ 2 := by
    have hre_le : (m * star m0).re ≤ ‖m‖ * ‖m0‖ := by
      have := Complex.re_le_norm (m * star m0); rwa [norm_mul, norm_star] at this
    have hprod_sq : (‖m‖ * ‖m0‖ + s0 * Real.sqrt (qVal ^ 2 - ‖m‖ ^ 2)) ^ 2 ≤ (qVal ^ 2) ^ 2 := by
      have h1 : s0 ^ 2 = qVal ^ 2 - ‖m0‖ ^ 2 := Real.sq_sqrt hs02_pos.le
      have h2 : (Real.sqrt (qVal ^ 2 - ‖m‖ ^ 2)) ^ 2 = qVal ^ 2 - ‖m‖ ^ 2 := Real.sq_sqrt hm2_nn
      nlinarith [sq_nonneg (‖m‖ * s0 - ‖m0‖ * Real.sqrt (qVal ^ 2 - ‖m‖ ^ 2))]
    linarith [le_of_sq_le_sq hprod_sq (sq_nonneg qVal)]
  have hsqrt_ub : Real.sqrt (qVal ^ 2 - ‖m‖ ^ 2) ≤ (qVal ^ 2 - (m * star m0).re) / s0 := by
    rw [le_div_iff₀ hs0_pos]; linarith
  have hproj1 : ((c1 - m) * star e).re ≤ B + (K / s0) * (qVal ^ 2 - (m * star m0).re) := by
    have h1 : ((c1 - m) * star e).re ≤ ‖m - c1‖ := by
      have := Complex.re_le_norm ((c1 - m) * star e); rwa [norm_mul, norm_star, he, mul_one, norm_sub_rev] at this
    have h2 := mul_le_mul_of_nonneg_left hsqrt_ub hK_nn
    rw [show K * ((qVal ^ 2 - (m * star m0).re) / s0) = (K / s0) * (qVal ^ 2 - (m * star m0).re) by ring] at h2
    exact le_trans h1 (le_trans hS1 (add_le_add le_rfl h2))
  have hproj2 : ((m - c2) * star w).re ≤ r2 * ‖w‖ := by
    have h1 : ((m - c2) * star w).re ≤ ‖m - c2‖ * ‖w‖ := by
      have := Complex.re_le_norm ((m - c2) * star w); rwa [norm_mul, norm_star] at this
    exact le_trans h1 (mul_le_mul_of_nonneg_right hS2 (norm_nonneg _))
  have hlin : ((c1 - m) * star e).re + ((m - c2) * star w).re + (K / s0) * (m * star m0).re =
      (c1 * star e).re - (c2 * star w).re := by
    have hw_star : star w = star e - ((K / s0 : ℝ) : ℂ) * star m0 := by
      dsimp only [w]; rw [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm ((starRingEnd ℂ) m0)]
    have hmw : (m * star w).re = (m * star e).re - (K / s0) * (m * star m0).re := by
      rw [hw_star, mul_sub, Complex.sub_re]
      have h1 : (m * (((K / s0 : ℝ) : ℂ) * star m0)).re = (K / s0) * (m * star m0).re := by
        rw [show m * (((K / s0 : ℝ) : ℂ) * star m0) = ((K / s0 : ℝ) : ℂ) * (m * star m0) by ring, Complex.re_ofReal_mul]
      rw [h1]
    rw [sub_mul, Complex.sub_re, sub_mul, Complex.sub_re] at *; linarith
  linarith

def dyadicMem (idx shift : Nat) (x : ℝ) : Prop :=
  (idx : ℝ) / (2 : ℝ) ^ shift ≤ x ∧ x ≤ ((idx + 1 : Nat) : ℝ) / (2 : ℝ) ^ shift

def Box7.Mem (b : Box7) (x0 x1 x2 x3 x4 x5 x6 : ℝ) : Prop :=
  dyadicMem b.i0 b.s0 x0 ∧ dyadicMem b.i1 b.s1 x1 ∧ dyadicMem b.i2 b.s2 x2 ∧
  dyadicMem b.i3 b.s3 x3 ∧ dyadicMem b.i4 b.s4 x4 ∧ dyadicMem b.i5 b.s5 x5 ∧ dyadicMem b.i6 b.s6 x6

lemma unitBox7_mem {x0 x1 x2 x3 x4 x5 x6 : ℝ}
    (h0 : 0 ≤ x0 ∧ x0 ≤ 1) (h1 : 0 ≤ x1 ∧ x1 ≤ 1) (h2 : 0 ≤ x2 ∧ x2 ≤ 1) (h3 : 0 ≤ x3 ∧ x3 ≤ 1)
    (h4 : 0 ≤ x4 ∧ x4 ≤ 1) (h5 : 0 ≤ x5 ∧ x5 ≤ 1) (h6 : 0 ≤ x6 ∧ x6 ≤ 1) :
    unitBox7.Mem x0 x1 x2 x3 x4 x5 x6 := by
  simp only [Box7.Mem, unitBox7, dyadicMem, Nat.cast_zero, zero_add, Nat.cast_one, pow_zero, div_one]
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma dyadicMem_split {idx shift : Nat} {x : ℝ} (h : dyadicMem idx shift x) :
    dyadicMem (idx * 2) (shift + 1) x ∨ dyadicMem (idx * 2 + 1) (shift + 1) x := by
  unfold dyadicMem at h ⊢
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ shift := by positivity
  have hlo : ((idx * 2 : Nat) : ℝ) / (2 : ℝ) ^ (shift + 1) = (idx : ℝ) / (2 : ℝ) ^ shift := by
    push_cast; rw [pow_succ]; field_simp [h2pos.ne']
  have hhi : (((idx * 2 + 1 + 1 : Nat) : ℝ)) / (2 : ℝ) ^ (shift + 1) = ((idx + 1 : Nat) : ℝ) / (2 : ℝ) ^ shift := by
    push_cast; rw [pow_succ]; field_simp [h2pos.ne']; ring
  by_cases hm : x ≤ ((idx * 2 + 1 : Nat) : ℝ) / (2 : ℝ) ^ (shift + 1)
  · left; exact ⟨by rw [hlo]; exact h.1, hm⟩
  · right; exact ⟨le_of_not_ge hm, by rw [hhi]; exact h.2⟩

lemma box7_split {b : Box7} {d : Nat} (hd : d < 7) {x0 x1 x2 x3 x4 x5 x6 : ℝ}
    (hb : b.Mem x0 x1 x2 x3 x4 x5 x6) :
    (splitLeft b d).Mem x0 x1 x2 x3 x4 x5 x6 ∨ (splitRight b d).Mem x0 x1 x2 x3 x4 x5 x6 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hb
  match d with
  | 0 => rcases dyadicMem_split h0 with h | h <;> [left; right] <;> exact ⟨h, h1, h2, h3, h4, h5, h6⟩
  | 1 => rcases dyadicMem_split h1 with h | h <;> [left; right] <;> exact ⟨h0, h, h2, h3, h4, h5, h6⟩
  | 2 => rcases dyadicMem_split h2 with h | h <;> [left; right] <;> exact ⟨h0, h1, h, h3, h4, h5, h6⟩
  | 3 => rcases dyadicMem_split h3 with h | h <;> [left; right] <;> exact ⟨h0, h1, h2, h, h4, h5, h6⟩
  | 4 => rcases dyadicMem_split h4 with h | h <;> [left; right] <;> exact ⟨h0, h1, h2, h3, h, h5, h6⟩
  | 5 => rcases dyadicMem_split h5 with h | h <;> [left; right] <;> exact ⟨h0, h1, h2, h3, h4, h, h6⟩
  | 6 => rcases dyadicMem_split h6 with h | h <;> [left; right] <;> exact ⟨h0, h1, h2, h3, h4, h5, h⟩
  | _ + 7 => omega

lemma ivAddSq_mem_norm_sq {a b : Iv} {c : ℂ} (hre : a.Mem c.re) (him : b.Mem c.im) :
    (ivAdd (ivSq a) (ivSq b)).Mem (‖c‖ ^ 2) := by
  rw [complex_norm_sq, sq, sq]; exact ivAdd_mem (ivSq_mem hre) (ivSq_mem him)

lemma ivSqrtLo_le_norm {a b : Iv} {c : ℂ} (hre : a.Mem c.re) (him : b.Mem c.im) :
    (ivSqrtLo (ivAdd (ivSq a) (ivSq b)) : ℝ) / SReal ≤ ‖c‖ := by
  have h1 := ivSqrtNN_mem_of_nonneg (ivAddSq_mem_norm_sq hre him) (sq_nonneg _); rw [Real.sqrt_sq (norm_nonneg c)] at h1; exact h1.1

lemma norm_le_ivSqrtHi {a b : Iv} {c : ℂ} (hre : a.Mem c.re) (him : b.Mem c.im) :
    ‖c‖ ≤ (ivSqrtHi (ivAdd (ivSq a) (ivSq b)) : ℝ) / SReal := by
  have h1 := ivSqrtNN_mem_of_nonneg (ivAddSq_mem_norm_sq hre him) (sq_nonneg _); rw [Real.sqrt_sq (norm_nonneg c)] at h1; exact h1.2

lemma ivSqrtHi_pt_ge {x : ℝ} {hi : Int} (hnn : 0 ≤ x) (hx : x ≤ (hi : ℝ) / SReal) :
    Real.sqrt x ≤ (ivSqrtHi (ivPt hi) : ℝ) / SReal :=
  le_trans (Real.sqrt_le_sqrt hx) (ivSqrtNN_mem_of_nonneg (ivPt_mem hi) (le_trans hnn hx)).2

lemma pos_of_mem_lo_pos {a : Iv} {x : ℝ} (hx : a.Mem x) (hpos : 0 < a.lo) : 0 < x :=
  lt_of_lt_of_le (div_pos (by exact_mod_cast hpos) SReal_pos) hx.1

lemma int_max0_div_le {a : Int} {x : ℝ} (hx : 0 ≤ x) (ha : (a : ℝ) / SReal ≤ x) :
    ((max 0 a : Int) : ℝ) / SReal ≤ x := by
  by_cases h : 0 ≤ a
  · rwa [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h)]; simp [hx]

lemma ivDivPos_lo_nonneg {a b : Iv} (ha : 0 ≤ a.lo) (hbh : 0 < b.hi) : 0 ≤ (ivDivPos a b).lo := by
  unfold ivDivPos; simp only [ha, ↓reduceIte, floorDiv]
  exact Int.ediv_nonneg (mul_nonneg ha (by unfold SC; norm_num)) hbh.le

end C42a
