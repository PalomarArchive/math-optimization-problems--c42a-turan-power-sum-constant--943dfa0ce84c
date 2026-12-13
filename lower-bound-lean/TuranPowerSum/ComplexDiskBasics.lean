module

public import TuranPowerSum.SecondMomentBounds


@[expose] public section

namespace C42a

open scoped BigOperators

lemma complex_norm_sq (c : ℂ) : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma complex_mul_star_eq (c : ℂ) : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
  have h : star c = (starRingEnd ℂ) c := rfl
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma complex_unit_mul_star {u : ℂ} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [complex_mul_star_eq, hu]; norm_num

lemma complex_unit_star_mul {u : ℂ} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [mul_comm, complex_unit_mul_star hu]

lemma powerSum_star {n : ℕ} (z : Fin n → ℂ) (l : ℕ) :
    powerSum (fun i => star (z i)) l = star (powerSum z l) := by
  unfold powerSum; rw [star_sum]; exact Finset.sum_congr rfl fun i _ => (star_pow (z i) l).symm

lemma prodPoly_star {α : Type*} (T : Finset α) (w : α → ℂ) :
    prodPoly T (fun i => star (w i)) = (prodPoly T w).map (starRingEnd ℂ) := by
  unfold prodPoly; rw [Polynomial.map_prod]
  exact Finset.prod_congr rfl fun i _ => by simp [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]

lemma bSeq_star {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    bSeq hn (fun i => star (z i)) j = star (bSeq hn z j) := by
  unfold bSeq polyCoeff; rw [prodPoly_star, Polynomial.coeff_map]; rfl

lemma CSeq_star {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    CSeq hn (fun i => star (z i)) j = star (CSeq hn z j) := by
  unfold CSeq; rw [star_sum]; exact Finset.sum_congr rfl fun i _ => bSeq_star hn z i

lemma complex_weighted_cs_sq {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f g : ι → ℂ)
    (hw : ∀ j ∈ S, 0 ≤ w j) :
    ‖∑ j ∈ S, (w j : ℂ) * f j * g j‖ ^ 2 ≤
      (∑ j ∈ S, w j * ‖f j‖ ^ 2) * (∑ j ∈ S, w j * ‖g j‖ ^ 2) := by
  have htri : ‖∑ j ∈ S, (w j : ℂ) * f j * g j‖ ≤ ∑ j ∈ S, w j * ‖f j‖ * ‖g j‖ := by
    calc ‖∑ j ∈ S, (w j : ℂ) * f j * g j‖
        ≤ ∑ j ∈ S, ‖(w j : ℂ) * f j * g j‖ := norm_sum_le _ _
      _ = ∑ j ∈ S, w j * ‖f j‖ * ‖g j‖ := Finset.sum_congr rfl fun j hj => by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j hj)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun j => Real.sqrt (w j) * ‖f j‖) (fun j => Real.sqrt (w j) * ‖g j‖)
  have h1 : ∑ j ∈ S, (Real.sqrt (w j) * ‖f j‖) * (Real.sqrt (w j) * ‖g j‖) = ∑ j ∈ S, w j * ‖f j‖ * ‖g j‖ := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsq := Real.mul_self_sqrt (hw j hj)
    calc (Real.sqrt (w j) * ‖f j‖) * (Real.sqrt (w j) * ‖g j‖)
        = (Real.sqrt (w j) * Real.sqrt (w j)) * ‖f j‖ * ‖g j‖ := by ring
      _ = w j * ‖f j‖ * ‖g j‖ := by rw [hsq]
  have h2 : ∑ j ∈ S, (Real.sqrt (w j) * ‖f j‖) ^ 2 = ∑ j ∈ S, w j * ‖f j‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [mul_pow, Real.sq_sqrt (hw j hj)]
  have h3 : ∑ j ∈ S, (Real.sqrt (w j) * ‖g j‖) ^ 2 = ∑ j ∈ S, w j * ‖g j‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj => by rw [mul_pow, Real.sq_sqrt (hw j hj)]
  rw [h1, h2, h3] at hcs; exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) hcs

lemma complex_variance_eq {ι : Type*} (S : Finset ι) (w : ι → ℝ) (f : ι → ℂ) (μ : ℂ)
    (hmean : ∑ j ∈ S, (w j : ℂ) * f j = ((∑ j ∈ S, w j : ℝ) : ℂ) * μ) :
    ∑ j ∈ S, w j * ‖f j - μ‖ ^ 2 = (∑ j ∈ S, w j * ‖f j‖ ^ 2) - (∑ j ∈ S, w j) * ‖μ‖ ^ 2 := by
  have hnorm : ∀ a b : ℂ, ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * (a * star b).re + ‖b‖ ^ 2 := fun a b => by
    rw [complex_norm_sq, complex_norm_sq, complex_norm_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hcross : ∑ j ∈ S, w j * (f j * star μ).re = (∑ j ∈ S, w j) * ‖μ‖ ^ 2 := by
    have h1 : ∑ j ∈ S, w j * (f j * star μ).re = ((∑ j ∈ S, (w j : ℂ) * f j) * star μ).re := by
      rw [Finset.sum_mul, Complex.re_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, Complex.re_ofReal_mul]
    rw [h1, hmean, mul_assoc, complex_mul_star_eq, ← Complex.ofReal_mul, Complex.ofReal_re]
  calc ∑ j ∈ S, w j * ‖f j - μ‖ ^ 2
      = ∑ j ∈ S, (w j * ‖f j‖ ^ 2 - 2 * (w j * (f j * star μ).re) + w j * ‖μ‖ ^ 2) :=
        Finset.sum_congr rfl fun j _ => by rw [hnorm]; ring
    _ = (∑ j ∈ S, w j * ‖f j‖ ^ 2) - 2 * (∑ j ∈ S, w j * (f j * star μ).re) + (∑ j ∈ S, w j) * ‖μ‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = (∑ j ∈ S, w j * ‖f j‖ ^ 2) - (∑ j ∈ S, w j) * ‖μ‖ ^ 2 := by rw [hcross]; ring

lemma complex_convex_norm_sq (lam : ℝ) (a b : ℂ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    ‖(lam : ℂ) * a + ((1 - lam : ℝ) : ℂ) * b‖ ^ 2 ≤ lam * ‖a‖ ^ 2 + (1 - lam) * ‖b‖ ^ 2 := by
  have hid : lam * ‖a‖ ^ 2 + (1 - lam) * ‖b‖ ^ 2 -
      ‖(lam : ℂ) * a + ((1 - lam : ℝ) : ℂ) * b‖ ^ 2 = lam * (1 - lam) * ‖a - b‖ ^ 2 := by
    rw [complex_norm_sq, complex_norm_sq, complex_norm_sq, complex_norm_sq]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
  have hnn : 0 ≤ lam * (1 - lam) * ‖a - b‖ ^ 2 := mul_nonneg (mul_nonneg h0 (by linarith)) (sq_nonneg _)
  linarith

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

noncomputable def dC : ℂ := (CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k) / (E.A : ℂ)
noncomputable def xC : ℂ := CSeq hn z (E.k - 1) / (E.X : ℂ)
noncomputable def muC : ℂ := E.dC * star E.xC / (rVal : ℂ)
noncomputable def PVal : ℝ := qVal ^ 2 - E.s ^ 2 / 2
noncomputable def zParam : ℝ := (‖E.dC‖ ^ 2 - E.s ^ 2 / 2) / E.PVal
noncomputable def sig2 : ℝ := qVal ^ 2 - ‖E.dC‖ ^ 2
noncomputable def RVal : ℝ := E.s / E.v
noncomputable def UC : ℂ := USeq hn z E.k
noncomputable def hVal : ℝ := ‖E.UC‖ / E.V
noncomputable def uC : ℂ := E.UC / (‖E.UC‖ : ℂ)
noncomputable def yC : ℂ := E.xC * star E.uC
noncomputable def mC : ℂ := (1 / (E.V : ℂ)) * ∑ j ∈ Finset.range E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j)
noncomputable def w0C : ℂ :=
  (2 * E.hVal : ℂ) - (E.RVal : ℂ) * E.yC - (E.yC / ((E.k : ℂ) * (E.v : ℂ))) * ((E.s : ℂ) - (rVal : ℂ) * E.muC)
noncomputable def c1C : ℂ := ((E.vm / E.v * (rVal / E.gam) : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC)
noncomputable def c2C : ℂ := (E.hVal : ℂ) * E.w0C
noncomputable def KVal : ℝ := (E.vm / E.v) * (Real.sqrt E.remVar / E.gam)

lemma norm_xC : ‖E.xC‖ = 1 := by
  unfold xC; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg E.X_pos.le]; exact div_self E.X_pos.ne'

lemma norm_dC_le : ‖E.dC‖ ≤ qVal := by
  unfold dC; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg E.A_pos.le, div_le_iff₀ E.A_pos]
  exact norm_N1_le hn z E.hz0 E.hS (by have := E.hk2; omega) (by have := E.hk_le; omega)

private lemma prod_k_re_sq_lt :
    (bSeq hn z E.k * star (CSeq hn z (E.k - 1))).re ^ 2 <
      (1 / 2 : ℝ) * (aSeq hn z E.k ^ 2 * E.X ^ 2) := by
  have hpos : 0 < rVal * aSeq hn z E.k * E.X := mul_pos (mul_pos rVal_pos E.hak_pos) E.X_pos
  have h1 : (bSeq hn z E.k * star (CSeq hn z (E.k - 1))).re ^ 2 < (rVal * aSeq hn z E.k * E.X) ^ 2 :=
    sq_lt_sq' (by linarith [E.hre_pos, hpos]) E.hkesc
  have h2 : (rVal * aSeq hn z E.k * E.X) ^ 2 = (1 / 2 : ℝ) * (aSeq hn z E.k ^ 2 * E.X ^ 2) := by
    rw [mul_pow, mul_pow, rVal_sq]; ring
  linarith

lemma s_sq_div_two_lt_norm_dC_sq : E.s ^ 2 / 2 < ‖E.dC‖ ^ 2 := by
  set u := (bSeq hn z E.k * star (CSeq hn z (E.k - 1))).re
  set v := (bSeq hn z E.k * star (CSeq hn z (E.k - 1))).im
  have huv : u ^ 2 + v ^ 2 = aSeq hn z E.k ^ 2 * E.X ^ 2 := by
    have h1 := complex_norm_sq (bSeq hn z E.k * star (CSeq hn z (E.k - 1)))
    rw [norm_mul, norm_star, mul_pow] at h1; exact h1.symm
  have hu_sq : u ^ 2 < (1 / 2) * (aSeq hn z E.k ^ 2 * E.X ^ 2) := E.prod_k_re_sq_lt
  have hv_sq : (1 / 2) * (aSeq hn z E.k ^ 2 * E.X ^ 2) < v ^ 2 := by linarith
  have hsq := complex_norm_sub_nat_sq (CSeq hn z (E.k - 1)) (bSeq hn z E.k) E.k
  have halg : ‖CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k‖ ^ 2 * aSeq hn z E.k ^ 2 =
      ((E.k : ℝ) * aSeq hn z E.k ^ 2 - u) ^ 2 + v ^ 2 := by
    change ‖CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k‖ ^ 2 =
        E.X ^ 2 + (E.k : ℝ) ^ 2 * aSeq hn z E.k ^ 2 - 2 * (E.k : ℝ) * u at hsq
    rw [hsq]; nlinarith
  have hgt : (1 / 2) * E.X ^ 2 * aSeq hn z E.k ^ 2 <
      ‖CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k‖ ^ 2 * aSeq hn z E.k ^ 2 := by
    nlinarith [sq_nonneg ((E.k : ℝ) * aSeq hn z E.k ^ 2 - u)]
  have hgt2 : (1 / 2) * E.X ^ 2 < ‖CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k‖ ^ 2 :=
    lt_of_mul_lt_mul_right hgt (sq_pos_of_pos E.hak_pos).le
  have hd_norm : ‖E.dC‖ = ‖CSeq hn z (E.k - 1) - (E.k : ℂ) * bSeq hn z E.k‖ / E.A := by
    unfold dC; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg E.A_pos.le]
  rw [hd_norm, div_pow, lt_div_iff₀ (sq_pos_of_pos E.A_pos)]
  have hs2 : E.s ^ 2 / 2 * E.A ^ 2 = (1 / 2) * E.X ^ 2 := by rw [E.X_eq_sA]; ring
  linarith

lemma PVal_pos : 0 < E.PVal := by
  unfold PVal
  exact sub_pos.2 (lt_of_lt_of_le E.s_sq_div_two_lt_norm_dC_sq (pow_le_pow_left₀ (norm_nonneg _) E.norm_dC_le 2))

lemma zParam_mem : 0 < E.zParam ∧ E.zParam ≤ 1 := by
  unfold zParam; have hP := E.PVal_pos
  exact ⟨div_pos (sub_pos.2 E.s_sq_div_two_lt_norm_dC_sq) hP,
    (div_le_one hP).2 (by unfold PVal; exact sub_le_sub_right (pow_le_pow_left₀ (norm_nonneg _) E.norm_dC_le 2) _)⟩

lemma sig2_eq : E.sig2 = (1 - E.zParam) * E.PVal := by
  unfold sig2 zParam; rw [sub_mul, one_mul, div_mul_cancel₀ _ E.PVal_pos.ne']; unfold PVal; ring

lemma norm_muC_sq : ‖E.muC‖ ^ 2 = E.s ^ 2 + 2 * E.zParam * E.PVal := by
  have h1 : ‖E.muC‖ ^ 2 = 2 * ‖E.dC‖ ^ 2 := by
    unfold muC; rw [norm_div, norm_mul, norm_star, E.norm_xC, mul_one, Complex.norm_real,
      Real.norm_of_nonneg rVal_pos.le, div_pow, rVal_sq]; ring
  have h2 : ‖E.dC‖ ^ 2 = E.s ^ 2 / 2 + E.zParam * E.PVal := by
    unfold zParam; rw [div_mul_cancel₀ _ E.PVal_pos.ne']; ring
  linarith

theorem mu_sos_param (him_nn : 0 ≤ E.muC.im) :
    ∃ uRe : ℝ, -1 ≤ uRe ∧ uRe ≤ 1 ∧
      E.muC.re = (E.s + uRe * Real.sqrt (2 * E.zParam * E.PVal)) / (2 * rVal) ∧
      E.muC.im = Real.sqrt
        ((E.s - uRe * Real.sqrt (2 * E.zParam * E.PVal)) ^ 2 / 2 + 2 * (1 - uRe ^ 2) * (E.zParam * E.PVal)) := by
  have hzP_pos : 0 < 2 * E.zParam * E.PVal := mul_pos (mul_pos (by norm_num) E.zParam_mem.1) E.PVal_pos
  set w := bSeq hn z E.k * star (CSeq hn z (E.k - 1))
  have hrmu : (rVal : ℂ) * E.muC = (E.s : ℂ) - (((E.k : ℝ) / (E.A * E.X) : ℝ) : ℂ) * w := by
    unfold muC dC xC
    have hr : (rVal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 rVal_pos.ne'
    have hA : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
    have hX : (E.X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.X_pos.ne'
    have hself := complex_mul_star_eq (CSeq hn z (E.k - 1))
    rw [mul_div_cancel₀ _ hr, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, sub_mul]
    have hself' : CSeq hn z (E.k - 1) * (starRingEnd ℂ) (CSeq hn z (E.k - 1)) = ((E.X ^ 2 : ℝ) : ℂ) := hself
    rw [hself', show (E.s : ℂ) = (E.X : ℂ) / (E.A : ℂ) by unfold s; push_cast; rfl]
    push_cast; field_simp [hA, hX]; dsimp only [w]; rw [Complex.star_def]; ring
  have hre_eq : rVal * E.muC.re = E.s - ((E.k : ℝ) / (E.A * E.X)) * w.re := by
    have h1 := congrArg Complex.re hrmu
    simpa only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using h1
  have him_eq : rVal * E.muC.im = -(((E.k : ℝ) / (E.A * E.X)) * w.im) := by
    have h1 := congrArg Complex.im hrmu
    simpa only [Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_sub] using h1
  have hre_lt_abs_im : w.re < |w.im| := by
    have huv : w.re ^ 2 + w.im ^ 2 = aSeq hn z E.k ^ 2 * E.X ^ 2 := by
      have h1 := complex_norm_sq w; rw [norm_mul, norm_star, mul_pow] at h1; exact h1.symm
    have hu_sq : w.re ^ 2 < (1 / 2) * (aSeq hn z E.k ^ 2 * E.X ^ 2) := E.prod_k_re_sq_lt
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) (by rw [sq_abs]; linarith)
  have hcoeff_pos : 0 < (E.k : ℝ) / (E.A * E.X) := div_pos E.kR_pos (mul_pos E.A_pos E.X_pos)
  have hdiff_pos : 0 < E.s - rVal * E.muC.re := by
    rw [show E.s - rVal * E.muC.re = ((E.k : ℝ) / (E.A * E.X)) * w.re by linarith]; exact mul_pos hcoeff_pos E.hre_pos
  have hdiff_lt : E.s - rVal * E.muC.re < rVal * E.muC.im := by
    have h1 : E.s - rVal * E.muC.re = ((E.k : ℝ) / (E.A * E.X)) * w.re := by linarith
    have h2 : rVal * E.muC.im = ((E.k : ℝ) / (E.A * E.X)) * |w.im| := by
      have habs : |rVal * E.muC.im| = ((E.k : ℝ) / (E.A * E.X)) * |w.im| := by
        rw [him_eq, abs_neg, abs_mul, abs_of_pos hcoeff_pos]
      rwa [abs_of_nonneg (mul_nonneg rVal_pos.le him_nn)] at habs
    rw [h1, h2]; exact mul_lt_mul_of_pos_left hre_lt_abs_im hcoeff_pos
  have hsq_bound : (2 * rVal * E.muC.re - E.s) ^ 2 < 2 * E.zParam * E.PVal := by
    have h1 := pow_lt_pow_left₀ hdiff_lt hdiff_pos.le (by norm_num : 2 ≠ 0)
    have hnorm : E.muC.re ^ 2 + E.muC.im ^ 2 = E.s ^ 2 + 2 * E.zParam * E.PVal := by
      rw [← E.norm_muC_sq, complex_norm_sq]
    have h2 : (rVal * E.muC.im) ^ 2 = (1 / 2) * E.muC.im ^ 2 := by rw [mul_pow, rVal_sq]
    have h3 : (E.s - rVal * E.muC.re) ^ 2 = E.s ^ 2 - 2 * rVal * E.s * E.muC.re + (1 / 2) * E.muC.re ^ 2 := by
      rw [sub_sq, mul_pow, rVal_sq]; ring
    have h4 : (2 * rVal * E.muC.re - E.s) ^ 2 = 2 * E.muC.re ^ 2 - 4 * rVal * E.s * E.muC.re + E.s ^ 2 := by
      have : (2 * rVal) ^ 2 = 2 := by rw [mul_pow, rVal_sq]; norm_num
      calc (2 * rVal * E.muC.re - E.s) ^ 2 = (2 * rVal) ^ 2 * E.muC.re ^ 2 - 4 * rVal * E.s * E.muC.re + E.s ^ 2 := by ring
        _ = _ := by rw [this]
    linarith
  set sq2zP := Real.sqrt (2 * E.zParam * E.PVal)
  have hsq2_pos : 0 < sq2zP := Real.sqrt_pos.2 hzP_pos
  set uRe := (2 * rVal * E.muC.re - E.s) / sq2zP
  have hu2_le : uRe ^ 2 ≤ 1 := by
    dsimp only [uRe, sq2zP]; rw [div_pow, Real.sq_sqrt hzP_pos.le, div_le_one hzP_pos]; exact hsq_bound.le
  have hu_abs : |uRe| ≤ 1 := by have := Real.sqrt_le_sqrt hu2_le; rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at this
  have hre_form : E.muC.re = (E.s + uRe * sq2zP) / (2 * rVal) := by
    dsimp only [uRe]; rw [div_mul_cancel₀ _ hsq2_pos.ne']
    have hr2 : 2 * rVal ≠ 0 := (mul_pos (by norm_num) rVal_pos).ne'; field_simp [hr2]; ring
  have him_sq : E.muC.im ^ 2 = (E.s - uRe * sq2zP) ^ 2 / 2 + 2 * (1 - uRe ^ 2) * (E.zParam * E.PVal) := by
    have hnorm : E.muC.re ^ 2 + E.muC.im ^ 2 = E.s ^ 2 + 2 * E.zParam * E.PVal := by
      rw [← E.norm_muC_sq, complex_norm_sq]
    have hre2 : E.muC.re ^ 2 = (E.s + uRe * sq2zP) ^ 2 / 2 := by rw [hre_form, div_pow, mul_pow, rVal_sq]; ring
    have hsq2 : sq2zP ^ 2 = 2 * E.zParam * E.PVal := Real.sq_sqrt hzP_pos.le
    calc E.muC.im ^ 2 = E.s ^ 2 + 2 * E.zParam * E.PVal - (E.s + uRe * sq2zP) ^ 2 / 2 := by linarith
      _ = E.s ^ 2 / 2 - E.s * uRe * sq2zP - uRe ^ 2 * sq2zP ^ 2 / 2 + 2 * E.zParam * E.PVal := by ring
      _ = _ := by
          have : (E.s - uRe * sq2zP) ^ 2 / 2 = E.s ^ 2 / 2 - E.s * uRe * sq2zP + uRe ^ 2 * sq2zP ^ 2 / 2 := by ring
          rw [this]; nlinarith [hsq2]
  refine ⟨uRe, (abs_le.1 hu_abs).1, (abs_le.1 hu_abs).2, hre_form, ?_⟩
  rw [← him_sq, Real.sqrt_sq him_nn]

end EscapeData

end C42a
