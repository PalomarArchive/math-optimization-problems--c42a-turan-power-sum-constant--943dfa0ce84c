module

public import TuranPowerSum.Disk1Identity


@[expose] public section

namespace C42a

open scoped BigOperators

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

theorem disk1_containment {m2Ub : ℝ} (hm2 : E.M2 / ((E.k : ℝ) ^ 2 * E.A) ≤ m2Ub) :
    let B := (E.vm / E.v) *
        (Real.sqrt (E.sig2 * max 0 (m2Ub - E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2)) /
          (E.gam * E.v)) + (E.s / ((E.k : ℝ) * E.v)) * qVal
    ‖E.mC - E.c1C‖ ≤ B + E.KVal * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2) := by
  intro B
  have hVm_ne : (E.Vm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.Vm_pos.ne'
  set mM : ℂ := (1 / (E.Vm : ℂ)) * ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)
  set T1 : ℂ := ∑ j ∈ Finset.Ico 1 E.k,
    ((E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j : ℝ) : ℂ) * (powerSum z (E.k - j) - mM)
  set T2 : ℂ := ∑ j ∈ Finset.range E.k,
    (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j) - E.hBarC) * (E.vjDir j * powerSum z (E.k - j) - E.dC)
  obtain ⟨uBd, huBd_norm, hm_decomp, hconv, hmM_diff⟩ := E.disk1_decomp_and_id
  have hT1_bound : ‖T1‖ ≤ E.V * Real.sqrt E.remVar * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2) := by
    have htri : ‖T1‖ ≤ ∑ j ∈ Finset.Ico 1 E.k, |E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j| * ‖powerSum z (E.k - j) - mM‖ := by
      calc ‖T1‖ ≤ ∑ j ∈ Finset.Ico 1 E.k, ‖((E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j : ℝ) : ℂ) * (powerSum z (E.k - j) - mM)‖ := norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs := weighted_cauchy_schwarz_sq (Finset.Ico 1 E.k) (fun j => XSeq hn z (j - 1))
      (fun j => ‖powerSum z (E.k - j) - mM‖) (fun j => |E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j|)
      (fun j hj => E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega))
    have hf1 : ∑ j ∈ Finset.Ico 1 E.k, |E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j| ^ 2 / XSeq hn z (j - 1) ≤ E.V * E.remVar := by
      rw [Finset.sum_congr rfl fun j _ => by
        rw [sq_abs, show (E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j) ^ 2 =
          ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 by ring]]
      have hP1 := mul_le_mul_of_nonneg_left E.pythagorean_P1 E.kA_pos.le
      rw [← mul_assoc, mul_one_div_cancel E.kA_pos.ne', one_mul] at hP1
      have hR : (E.k : ℝ) * E.A * E.remNum = E.V * E.remVar := by unfold remVar v; field_simp [E.A_pos.ne', E.kR_pos.ne', E.V_pos.ne']
      linarith
    have hf2 : ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * ‖powerSum z (E.k - j) - mM‖ ^ 2 ≤ E.V * (qVal ^ 2 - ‖E.mC‖ ^ 2) := by
      rw [complex_variance_eq (Finset.Ico 1 E.k) (fun j => XSeq hn z (j - 1)) (fun j => powerSum z (E.k - j)) mM
        (by rw [show (∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1)) = E.Vm from rfl]; dsimp only [mM]; rw [← mul_assoc, mul_one_div_cancel hVm_ne, one_mul])]
      have hS2 : ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * ‖powerSum z (E.k - j)‖ ^ 2 ≤ E.Vm * qVal ^ 2 := by
        calc _ ≤ ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * qVal ^ 2 := Finset.sum_le_sum fun j hj => by
              have hjk := (Finset.mem_Ico.1 hj).2
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩)) 2) (XSeq_nonneg hn z (j - 1))
          _ = E.Vm * qVal ^ 2 := by rw [← Finset.sum_mul]; rfl
      rw [show ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) = E.Vm from rfl]
      rw [mul_sub] at hconv
      change E.Vm * qVal ^ 2 - E.Vm * ‖mM‖ ^ 2 ≤ E.V * (qVal ^ 2 - ‖E.mC‖ ^ 2) at hconv
      linarith [hS2, hconv]
    have hq2m_nn : 0 ≤ qVal ^ 2 - ‖E.mC‖ ^ 2 := by linarith [pow_le_pow_left₀ (norm_nonneg _) E.norm_mC_le 2]
    have hT1_sq : ‖T1‖ ^ 2 ≤ (E.V * Real.sqrt E.remVar * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2)) ^ 2 := by
      have hcomm : ∑ j ∈ Finset.Ico 1 E.k, ‖powerSum z (E.k - j) - mM‖ * |E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j| =
          ∑ j ∈ Finset.Ico 1 E.k, |E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j| * ‖powerSum z (E.k - j) - mM‖ :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hcomm] at hcs
      have h1nn : 0 ≤ ∑ j ∈ Finset.Ico 1 E.k, |E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j| ^ 2 / XSeq hn z (j - 1) :=
        Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).le
      have hprod := mul_le_mul hf2 hf1 h1nn (mul_nonneg E.V_pos.le hq2m_nn)
      rw [show (E.V * Real.sqrt E.remVar * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2)) ^ 2 = (E.V * (qVal ^ 2 - ‖E.mC‖ ^ 2)) * (E.V * E.remVar) by
        rw [mul_pow, mul_pow, Real.sq_sqrt E.remVar_nonneg, Real.sq_sqrt hq2m_nn]; ring]
      exact le_trans (pow_le_pow_left₀ (norm_nonneg _) htri 2) (le_trans hcs hprod)
    exact le_of_sq_le_sq hT1_sq (by positivity [E.V_pos])
  set radArg := max 0 (m2Ub - E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2)
  have hT2_bound : ‖T2‖ ≤ (E.k : ℝ) * E.A * Real.sqrt (E.sig2 * radArg) := by
    have hcs := complex_weighted_cs_sq (Finset.range E.k) (fun j => aSeq hn z j)
      (fun j => (j : ℂ) * star (E.vjDir j) - E.hBarC) (fun j => E.vjDir j * powerSum z (E.k - j) - E.dC)
      (fun j _ => aSeq_nonneg hn z j)
    have hA_sumR : ∑ j ∈ Finset.range E.k, aSeq hn z j = E.A := by
      unfold A ASeq
      have hk : E.k = E.k - 1 + 1 := by have := E.hk2; omega
      rw [← hk]
    have hhBar_norm : ‖E.hBarC‖ = (E.k : ℝ) * E.v * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ := by
      dsimp only [hBarC]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg E.V_pos.le E.A_pos.le),
        norm_star, E.norm_uC, mul_one]
      have hVA : E.V / E.A = (E.k : ℝ) * E.v := by unfold v; field_simp [E.A_pos.ne', E.kR_pos.ne']
      have hy_eq : ‖(E.RVal : ℂ) * star E.yC - (E.hVal : ℂ)‖ = ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ := by
        have hmul : E.yC * ((E.RVal : ℂ) * star E.yC - (E.hVal : ℂ)) = (E.RVal : ℂ) - (E.hVal : ℂ) * E.yC := by
          calc _ = (E.RVal : ℂ) * (E.yC * star E.yC) - (E.hVal : ℂ) * E.yC := by ring
            _ = _ := by rw [complex_unit_mul_star E.norm_yC, mul_one]
        rw [← hmul, norm_mul, E.norm_yC, one_mul]
      rw [hVA, hy_eq]
    have hvarH : ∑ j ∈ Finset.range E.k, aSeq hn z j * ‖(j : ℂ) * star (E.vjDir j) - E.hBarC‖ ^ 2 ≤
        (E.k : ℝ) ^ 2 * E.A * radArg := by
      rw [complex_variance_eq (Finset.range E.k) (fun j => aSeq hn z j) (fun j => (j : ℂ) * star (E.vjDir j))
        E.hBarC (by rw [hA_sumR]; exact E.hhBar_sum_eq), hA_sumR, hhBar_norm]
      have hM2_eq : ∑ j ∈ Finset.range E.k, aSeq hn z j * ‖(j : ℂ) * star (E.vjDir j)‖ ^ 2 = E.M2 := by
        unfold M2; refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_mul, Complex.norm_natCast, norm_star, E.vjDir_norm j, mul_one]; ring
      rw [hM2_eq]
      have hM2_le : E.M2 ≤ (E.k : ℝ) ^ 2 * E.A * m2Ub := by
        rwa [div_le_iff₀ (mul_pos (sq_pos_of_pos E.kR_pos) E.A_pos), mul_comm] at hm2
      have h1 := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (m2Ub - E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2))
        (by positivity [E.A_pos] : 0 ≤ (E.k : ℝ) ^ 2 * E.A)
      have h2 : E.A * ((E.k : ℝ) * E.v * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖) ^ 2 =
          (E.k : ℝ) ^ 2 * E.A * (E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2) := by ring
      linarith
    have hvarY : ∑ j ∈ Finset.range E.k, aSeq hn z j * ‖E.vjDir j * powerSum z (E.k - j) - E.dC‖ ^ 2 ≤ E.A * E.sig2 := by
      rw [complex_variance_eq (Finset.range E.k) (fun j => aSeq hn z j) (fun j => E.vjDir j * powerSum z (E.k - j))
        E.dC (by rw [hA_sumR]; exact E.hAd_sum_eq), hA_sumR]
      have hS2 : ∑ j ∈ Finset.range E.k, aSeq hn z j * ‖E.vjDir j * powerSum z (E.k - j)‖ ^ 2 ≤ E.A * qVal ^ 2 := by
        calc _ ≤ ∑ j ∈ Finset.range E.k, aSeq hn z j * qVal ^ 2 := Finset.sum_le_sum fun j hj => by
              rw [norm_mul, E.vjDir_norm j, one_mul]; have hjk := Finset.mem_range.1 hj
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
                (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by omega, by have := E.hk_le; omega⟩)) 2) (aSeq_nonneg hn z j)
          _ = E.A * qVal ^ 2 := by rw [← Finset.sum_mul, hA_sumR]
      unfold sig2; linarith
    have hsig_nn : 0 ≤ E.sig2 := by unfold sig2; linarith [pow_le_pow_left₀ (norm_nonneg _) E.norm_dC_le 2]
    have hrad_nn : 0 ≤ radArg := le_max_left _ _
    have hY_nn : 0 ≤ ∑ j ∈ Finset.range E.k, aSeq hn z j * ‖E.vjDir j * powerSum z (E.k - j) - E.dC‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (aSeq_nonneg hn z j) (sq_nonneg _)
    have hT2_sq : ‖T2‖ ^ 2 ≤ ((E.k : ℝ) * E.A * Real.sqrt (E.sig2 * radArg)) ^ 2 := by
      rw [show ((E.k : ℝ) * E.A * Real.sqrt (E.sig2 * radArg)) ^ 2 = ((E.k : ℝ) ^ 2 * E.A * radArg) * (E.A * E.sig2) by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hsig_nn hrad_nn)]; ring]
      exact le_trans hcs (mul_le_mul hvarH hvarY hY_nn (by positivity [E.A_pos]))
    exact le_of_sq_le_sq hT2_sq (by positivity [E.kR_pos, E.A_pos])
  have hgamV_pos : 0 < E.gam * E.V := mul_pos E.gam_pos E.V_pos
  have hmM_norm : ‖mM - ((rVal / E.gam : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC)‖ ≤
      (Real.sqrt E.remVar / E.gam) * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2) + Real.sqrt (E.sig2 * radArg) / (E.gam * E.v) := by
    have h1 : (E.gam * E.V) * ‖mM - ((rVal / E.gam : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC)‖ ≤ ‖T1‖ + ‖T2‖ := by
      calc _ = ‖((E.gam * E.V : ℝ) : ℂ) * (mM - ((rVal / E.gam : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC))‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgamV_pos.le]
        _ = ‖T1 + T2‖ := by rw [hmM_diff]
        _ ≤ _ := norm_add_le _ _
    have hdiv := div_le_div_of_nonneg_right (le_trans h1 (add_le_add hT1_bound hT2_bound)) hgamV_pos.le
    rw [mul_div_cancel_left₀ _ hgamV_pos.ne', add_div] at hdiv
    rw [show E.V * Real.sqrt E.remVar * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2) / (E.gam * E.V) =
        Real.sqrt E.remVar / E.gam * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2) by field_simp [E.gam_pos.ne', E.V_pos.ne'],
      show (E.k : ℝ) * E.A * Real.sqrt (E.sig2 * radArg) / (E.gam * E.V) =
        Real.sqrt (E.sig2 * radArg) / (E.gam * E.v) by unfold v; field_simp [E.gam_pos.ne', E.V_pos.ne', E.A_pos.ne', E.kR_pos.ne']] at hdiv
    exact hdiv
  have hmc1_eq : E.mC - E.c1C = ((E.vm / E.v : ℝ) : ℂ) * (mM - ((rVal / E.gam : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC)) +
      ((E.s / ((E.k : ℝ) * E.v) : ℝ) : ℂ) * uBd := by rw [hm_decomp]; unfold c1C; push_cast; ring
  rw [hmc1_eq]
  have hvmv_nn : 0 ≤ E.vm / E.v := div_nonneg E.vm_pos.le E.v_pos.le
  have hskv_nn : 0 ≤ E.s / ((E.k : ℝ) * E.v) := div_nonneg E.s_pos.le (mul_pos E.kR_pos E.v_pos).le
  calc _ ≤ ‖((E.vm / E.v : ℝ) : ℂ) * (mM - ((rVal / E.gam : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC))‖ +
          ‖((E.s / ((E.k : ℝ) * E.v) : ℝ) : ℂ) * uBd‖ := norm_add_le _ _
    _ = (E.vm / E.v) * ‖mM - ((rVal / E.gam : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC)‖ +
          (E.s / ((E.k : ℝ) * E.v)) * ‖uBd‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hvmv_nn, Real.norm_of_nonneg hskv_nn]
    _ ≤ (E.vm / E.v) * (Real.sqrt E.remVar / E.gam * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2) +
          Real.sqrt (E.sig2 * radArg) / (E.gam * E.v)) + (E.s / ((E.k : ℝ) * E.v)) * qVal :=
        add_le_add (mul_le_mul_of_nonneg_left hmM_norm hvmv_nn) (mul_le_mul_of_nonneg_left huBd_norm hskv_nn)
    _ = _ := by dsimp only [B, KVal]; ring

lemma m2aCand_sound {cn cd sHi q0Hi wSubLo tTermHi : Int} {gamM vM : Iv} (hcd : 0 < cd)
    (hsHi : E.s ≤ (sHi : ℝ) / SReal) (hq0Hi : E.Q0 ≤ (q0Hi : ℝ) / SReal)
    (hwSubLo : (wSubLo : ℝ) / SReal ≤ max 0 ((E.v - E.th * E.t) / rVal) * (1 / (E.k : ℝ)))
    (htTermHi : 2 * min (1 / 2 : ℝ) E.th * E.t / rVal ≤ (tTermHi : ℝ) / SReal)
    (hgamM : gamM.Mem E.gamM) (hvM : vM.Mem E.vm) :
    E.M2 / ((E.k : ℝ) ^ 2 * E.A) ≤ (m2aCand cn cd sHi q0Hi wSubLo tTermHi gamM vM : ℝ) / SReal := by
  set cShR : ℝ := (cn : ℝ) / (cd : ℝ)
  have hcdR : (0 : ℝ) < (cd : ℝ) := by exact_mod_cast hcd
  have h3cd2 : (0 : Int) < 3 * cd * cd := by nlinarith
  have hcSh_mem : (ivConst cn cd).Mem cShR := ivConst_mem cn cd hcd
  have hcoeff_eq : ((cd * cd - 3 * cn * cd + 3 * cn * cn : Int) : ℝ) / ((3 * cd * cd : Int) : ℝ) = 1 / 3 - cShR + cShR ^ 2 := by
    push_cast; dsimp only [cShR]; field_simp [hcdR.ne']
  have hcoeff_mem : (ivConst (cd * cd - 3 * cn * cd + 3 * cn * cn) (3 * cd * cd)).Mem (1 / 3 - cShR + cShR ^ 2) := by
    rw [← hcoeff_eq]; exact ivConst_mem _ _ h3cd2
  have hshift_mem := ivMul_mem hcSh_mem (ivMul_mem (ivSub_mem hgamM rIv_mem) hvM)
  have hQ0_nn : 0 ≤ E.Q0 := by
    have := E.remNum_nonneg; unfold EscapeData.remNum at this; nlinarith [mul_nonneg (sq_nonneg (E.gamM - rVal)) E.vm_pos.le]
  have hcoeff_nn : 0 ≤ 1 / 3 - cShR + cShR ^ 2 := by nlinarith [sq_nonneg (cShR - 1 / 2)]
  have hrad_le : E.s * (1 / 3 - cShR + cShR ^ 2) * E.Q0 ≤
      ((sHi : ℝ) / SReal) * ((1 / 3 - cShR + cShR ^ 2) * ((q0Hi : ℝ) / SReal)) := by
    have h1 := mul_le_mul_of_nonneg_left hq0Hi hcoeff_nn
    have h2 := mul_le_mul hsHi h1 (mul_nonneg hcoeff_nn hQ0_nn) (le_trans E.s_pos.le hsHi); linarith
  have hrad_mem := ivMul_mem (ivPt_mem sHi) (ivMul_mem hcoeff_mem (ivPt_mem q0Hi))
  have hsqrt_le : Real.sqrt (E.s * (1 / 3 - cShR + cShR ^ 2) * E.Q0) ≤
      (ivSqrtHi (ivMul (ivPt sHi) (ivMul (ivConst (cd * cd - 3 * cn * cd + 3 * cn * cn) (3 * cd * cd)) (ivPt q0Hi))) : ℝ) / SReal := by
    have hr_nn : 0 ≤ ((sHi : ℝ) / SReal) * ((1 / 3 - cShR + cShR ^ 2) * ((q0Hi : ℝ) / SReal)) := le_trans (by positivity [E.s_pos]) hrad_le
    exact le_trans (Real.sqrt_le_sqrt hrad_le) (ivSqrtNN_mem_of_nonneg hrad_mem hr_nn).2
  set b2rInt : Int := (ivMul (ivConst cn cd) (ivMul (ivSub gamM rIv) vM)).hi +
    ivSqrtHi (ivMul (ivPt sHi) (ivMul (ivConst (cd * cd - 3 * cn * cd + 3 * cn * cn) (3 * cd * cd)) (ivPt q0Hi)))
  have hb2r_le : cShR * (E.gamM - rVal) * E.vm + Real.sqrt (E.s * (1 / 3 - cShR + cShR ^ 2) * E.Q0) ≤ (b2rInt : ℝ) / SReal := by
    rw [show (b2rInt : ℝ) / SReal = ((ivMul (ivConst cn cd) (ivMul (ivSub gamM rIv) vM)).hi : ℝ) / SReal +
        (ivSqrtHi (ivMul (ivPt sHi) (ivMul (ivConst (cd * cd - 3 * cn * cd + 3 * cn * cn) (3 * cd * cd)) (ivPt q0Hi))) : ℝ) / SReal by
      dsimp only [b2rInt]; rw [Int.cast_add, add_div]]
    have hsh := hshift_mem.2; linarith
  have hm2a := E.M2_div_le_m2a cShR; unfold m2aCand; dsimp only
  have hceil := div_le_ceilDiv (SC - wSubLo + 4 * b2rInt + tTermHi) 5 (by norm_num)
  have hSC : (SC : ℝ) / SReal = 1 := div_self SReal_pos.ne'
  have hnum_le : 1 - max 0 ((E.v - E.th * E.t) / rVal) * (1 / (E.k : ℝ)) +
      4 * (cShR * (E.gamM - rVal) * E.vm + Real.sqrt (E.s * (1 / 3 - cShR + cShR ^ 2) * E.Q0)) +
      2 * min (1 / 2 : ℝ) E.th * E.t / rVal ≤ ((SC - wSubLo + 4 * b2rInt + tTermHi : Int) : ℝ) / SReal := by
    push_cast
    calc _ ≤ (SC : ℝ) / SReal - (wSubLo : ℝ) / SReal + 4 * ((b2rInt : ℝ) / SReal) + (tTermHi : ℝ) / SReal := by linarith
      _ = ((SC : ℝ) - (wSubLo : ℝ) + 4 * (b2rInt : ℝ) + (tTermHi : ℝ)) / SReal := by ring
  have h5 : ((SC - wSubLo + 4 * b2rInt + tTermHi : Int) : ℝ) / SReal / 5 ≤
      (ceilDiv (SC - wSubLo + 4 * b2rInt + tTermHi) 5 : ℝ) / SReal := by
    have h1 := div_le_div_of_nonneg_right hceil SReal_pos.le; push_cast at h1
    linarith [show ((SC : ℝ) - (wSubLo : ℝ) + 4 * (b2rInt : ℝ) + (tTermHi : ℝ)) / 5 / SReal =
        ((SC - wSubLo + 4 * b2rInt + tTermHi : Int) : ℝ) / SReal / 5 by push_cast; ring]
  linarith

lemma checkRule2_contradiction {c1Re c1Im c2Re c2Im : Iv} {kHi r2Hi bHi : Int}
    (hc1Re : c1Re.Mem E.c1C.re) (hc1Im : c1Im.Mem E.c1C.im)
    (hc2Re : c2Re.Mem E.c2C.re) (hc2Im : c2Im.Mem E.c2C.im)
    (hK_nn : 0 ≤ (kHi : ℝ) / SReal)
    (hS1 : ‖E.mC - E.c1C‖ ≤ (bHi : ℝ) / SReal + ((kHi : ℝ) / SReal) * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2))
    (hS2 : ‖E.mC - E.c2C‖ ≤ (r2Hi : ℝ) / SReal)
    (hchk : checkRule2 c1Re c1Im c2Re c2Im kHi r2Hi bHi = true) : False := by
  unfold checkRule2 at hchk
  have hmargin := of_decide_eq_true hchk
  have hrule2 := rule2_no_common_point hK_nn hS1 hS2
  have hdRe : (ivSub c1Re c2Re).Mem (E.c1C - E.c2C).re := ivSub_mem hc1Re hc2Re
  have hdIm : (ivSub c1Im c2Im).Mem (E.c1C - E.c2C).im := ivSub_mem hc1Im hc2Im
  have hdist := ivSqrtLo_le_norm hdRe hdIm
  have hc2Abs := ivSqrtLo_le_norm hc2Re hc2Im
  set mLbInt : Int := max 0 (ivSqrtLo (ivAdd (ivSq c2Re) (ivSq c2Im)) - r2Hi)
  have hmLb_le : (mLbInt : ℝ) / SReal ≤ max 0 (‖E.c2C‖ - (r2Hi : ℝ) / SReal) := by
    apply int_max0_div_le (le_max_left _ _); rw [Int.cast_sub, sub_div]; exact le_trans (by linarith) (le_max_right _ _)
  have hmLb_nn : 0 ≤ (mLbInt : ℝ) / SReal := div_nonneg (by exact_mod_cast le_max_left (0 : Int) _) SReal_pos.le
  have hsq_mLb : ((ivSq (ivPt mLbInt)).lo : ℝ) / SReal ≤ (max 0 (‖E.c2C‖ - (r2Hi : ℝ) / SReal)) ^ 2 := by
    have h1 := (ivSq_mem (ivPt_mem mLbInt)).1; have h2 := pow_le_pow_left₀ hmLb_nn hmLb_le 2; rw [sq] at h2; linarith
  set remQHi : Int := max 0 (q2Iv.hi - (ivSq (ivPt mLbInt)).lo)
  have hremQ_le : max 0 (qVal ^ 2 - (max 0 (‖E.c2C‖ - (r2Hi : ℝ) / SReal)) ^ 2) ≤ (remQHi : ℝ) / SReal := by
    dsimp only [remQHi]; rw [max_le_iff]; refine ⟨div_nonneg (by exact_mod_cast le_max_left (0 : Int) _) SReal_pos.le, ?_⟩
    have hq2 : qVal ^ 2 ≤ (q2Iv.hi : ℝ) / SReal := q2Iv_mem.2
    have hge : ((q2Iv.hi - (ivSq (ivPt mLbInt)).lo : Int) : ℝ) / SReal ≤
        ((max 0 (q2Iv.hi - (ivSq (ivPt mLbInt)).lo) : Int) : ℝ) / SReal :=
      div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) _) SReal_pos.le
    rw [Int.cast_sub, sub_div] at hge; linarith
  have hsqrt_le := ivSqrtHi_pt_ge (le_max_left (0 : ℝ) _) hremQ_le
  have hKterm : ((kHi : ℝ) / SReal) * Real.sqrt (max 0 (qVal ^ 2 - (max 0 (‖E.c2C‖ - (r2Hi : ℝ) / SReal)) ^ 2)) ≤
      ((ivMul (ivPt kHi) (ivPt (ivSqrtHi (ivPt remQHi)))).hi : ℝ) / SReal := by
    have h1 := mul_le_mul_of_nonneg_left hsqrt_le hK_nn
    have h2 := (ivMul_mem (ivPt_mem kHi) (ivPt_mem (ivSqrtHi (ivPt remQHi)))).2; linarith
  have hmR : (0 : ℝ) < ((ivSqrtLo (ivAdd (ivSq (ivSub c1Re c2Re)) (ivSq (ivSub c1Im c2Im))) - r2Hi - bHi -
      (ivMul (ivPt kHi) (ivPt (ivSqrtHi (ivPt remQHi)))).hi : Int) : ℝ) / SReal :=
    div_pos (by exact_mod_cast hmargin) SReal_pos
  simp only [Int.cast_sub, sub_div] at hmR; linarith

end EscapeData

end C42a
