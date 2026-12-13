module

public import TuranPowerSum.Disk1AndM2a


@[expose] public section

namespace C42a

open scoped BigOperators

lemma guard_pos_lo {P : Prop} [Decidable P] {k : Bool}
    (h : (if !(decide P) then false else k) = true) : P ∧ k = true := by
  by_cases hp : P
  · rw [decide_eq_true hp] at h; exact ⟨hp, by simpa using h⟩
  · rw [decide_eq_false hp] at h; simp at h

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

lemma selectM2Hi_sound {m2Mode sHi q0Hi remVarHi vHi wSubLo tTermHi : Int} {mNorm gamM vM : Iv}
    (hsHi : E.s ≤ (sHi : ℝ) / SReal) (hq0Hi : E.Q0 ≤ (q0Hi : ℝ) / SReal)
    (hremVarHi : E.remVar ≤ (remVarHi : ℝ) / SReal) (hvHi : E.v ≤ (vHi : ℝ) / SReal)
    (hwSubLo : (wSubLo : ℝ) / SReal ≤ max 0 ((E.v - E.th * E.t) / rVal) * (1 / (E.k : ℝ)))
    (htTermHi : 2 * min (1 / 2 : ℝ) E.th * E.t / rVal ≤ (tTermHi : ℝ) / SReal)
    (hmNorm : mNorm.Mem E.mNorm) (hgamM : gamM.Mem E.gamM) (hvM : vM.Mem E.vm) :
    E.M2 / ((E.k : ℝ) ^ 2 * E.A) ≤
      (selectM2Hi m2Mode sHi q0Hi remVarHi vHi wSubLo tTermHi mNorm gamM vM : ℝ) / SReal := by
  unfold selectM2Hi
  split_ifs with h0 h1 h2 h3 h4 h5
  · exact le_trans E.M2_div_le_mNorm hmNorm.2
  · dsimp only
    split_ifs with hrg
    · exact le_trans E.M2_div_le_mNorm hmNorm.2
    · have hrg' : 0 < (ivMul rIv gamM).lo := of_decide_eq_true (by simpa using hrg)
      have hrg_mem : (ivMul rIv gamM).Mem (rVal * E.gamM) := ivMul_mem rIv_mem hgamM
      have hcg_mem := ivDivPos_mem twoIv_mem hrg_mem hrg'
      set cgR : ℝ := 2 / (rVal * E.gamM)
      have hcgR_pos : 0 < cgR := by dsimp only [cgR]; positivity [rVal_pos, E.gamM_pos]
      have hprod_le : E.s * E.remVar * E.v ≤ ((sHi : ℝ) / SReal) * (((remVarHi : ℝ) / SReal) * ((vHi : ℝ) / SReal)) := by
        have ha := mul_le_mul hremVarHi hvHi E.v_pos.le (le_trans E.remVar_nonneg hremVarHi)
        have hb := mul_le_mul hsHi ha (mul_nonneg E.remVar_nonneg E.v_pos.le) (le_trans E.s_pos.le hsHi); linarith
      have hprod_mem := ivMul_mem (ivPt_mem sHi) (ivMul_mem (ivPt_mem remVarHi) (ivPt_mem vHi))
      have h12m : (⟨12 * SC, 12 * SC⟩ : Iv).Mem (12 : ℝ) := by
        constructor <;> (show _; unfold SReal SC; norm_num)
      have hdiv12_mem := ivDivPos_mem hprod_mem h12m (by unfold SC; norm_num)
      set b2gInt : Int := ivSqrtHi (ivDivPos (ivMul (ivPt sHi) (ivMul (ivPt remVarHi) (ivPt vHi))) ⟨12 * SC, 12 * SC⟩)
      have hb2g_le : Real.sqrt (E.s * E.remVar * E.v / 12) ≤ (b2gInt : ℝ) / SReal := by
        have hdiv_le := div_le_div_of_nonneg_right hprod_le (by norm_num : (0 : ℝ) ≤ 12)
        have hr_nn : 0 ≤ ((sHi : ℝ) / SReal) * (((remVarHi : ℝ) / SReal) * ((vHi : ℝ) / SReal)) / 12 :=
          le_trans (by positivity [E.s_pos, E.remVar_nonneg, E.v_pos]) hdiv_le
        exact le_trans (Real.sqrt_le_sqrt hdiv_le) (ivSqrtNN_mem_of_nonneg hdiv12_mem hr_nn).2
      have hnum_le : 1 - max 0 ((E.v - E.th * E.t) / rVal) * (1 / (E.k : ℝ)) +
          cgR * Real.sqrt (E.s * E.remVar * E.v / 12) + 2 * min (1 / 2 : ℝ) E.th * E.t / rVal ≤
          ((SC - wSubLo + tTermHi : Int) : ℝ) / SReal + cgR * ((b2gInt : ℝ) / SReal) := by
        have hSC : (SC : ℝ) / SReal = 1 := div_self SReal_pos.ne'
        have hcgm := mul_le_mul_of_nonneg_left hb2g_le hcgR_pos.le
        have hcast : ((SC - wSubLo + tTermHi : Int) : ℝ) / SReal = 1 - (wSubLo : ℝ) / SReal + (tTermHi : ℝ) / SReal := by
          push_cast; rw [add_div, sub_div, hSC]
        linarith
      have hnum_mem := ivAdd_mem (ivPt_mem (SC - wSubLo + tTermHi)) (ivMul_mem hcg_mem (ivPt_mem b2gInt))
      have hden_mem := ivAdd_mem oneIv_mem hcg_mem
      have hcg_lo_nn : 0 ≤ (ivDivPos twoIv (ivMul rIv gamM)).lo := by
        have ha : (0 : ℝ) < rVal * E.gamM := mul_pos rVal_pos E.gamM_pos
        have hb : (0 : ℝ) < ((ivMul rIv gamM).hi : ℝ) / SReal := lt_of_lt_of_le ha hrg_mem.2
        have hc : (0 : ℝ) < ((ivMul rIv gamM).hi : ℝ) := by
          have := mul_pos hb SReal_pos; rwa [div_mul_cancel₀ _ SReal_pos.ne'] at this
        exact ivDivPos_lo_nonneg (by unfold twoIv SC; norm_num) (by exact_mod_cast hc)
      have hden_pos : 0 < (ivAdd oneIv (ivDivPos twoIv (ivMul rIv gamM))).lo := by
        change 0 < SC + (ivDivPos twoIv (ivMul rIv gamM)).lo; unfold SC; omega
      have hquot_mem := ivDivPos_mem hnum_mem hden_mem hden_pos
      exact le_trans E.M2_div_le_m2b (le_trans (div_le_div_of_nonneg_right hnum_le (by positivity)) hquot_mem.2)
  · exact E.m2aCand_sound (by norm_num) hsHi hq0Hi hwSubLo htTermHi hgamM hvM
  · exact E.m2aCand_sound (by norm_num) hsHi hq0Hi hwSubLo htTermHi hgamM hvM
  · exact E.m2aCand_sound (by norm_num) hsHi hq0Hi hwSubLo htTermHi hgamM hvM
  · exact E.m2aCand_sound (by norm_num) hsHi hq0Hi hwSubLo htTermHi hgamM hvM
  · exact le_trans E.M2_div_le_mNorm hmNorm.2

lemma checkLeafStage2_disks_setup {tIv s v invK th z h yIm yRe vM mNorm gam gamM
    reMu imMu rV tauK w0Re w0Im w0Sq pIv scaleV : Iv}
    {q0Hi remVarHi kHi : Int}
    (hinvK_lo_nn : 0 ≤ invK.lo) (hv_pos : 0 < v.lo) (hgam_pos : 0 < gam.lo)
    (ht : tIv.Mem E.t) (hs : s.Mem E.s) (hv : v.Mem E.v)
    (hinvK : invK.Mem (1 / (E.k : ℝ))) (hth : th.Mem E.th) (hz : z.Mem E.zParam)
    (hh : h.Mem E.hVal) (hyIm : yIm.Mem E.yC.im) (hyRe : yRe.Mem E.yC.re)
    (hvM : vM.Mem E.vm) (hmNorm : mNorm.Mem E.mNorm) (hgam : gam.Mem E.gam) (hgamM : gamM.Mem E.gamM)
    (hreMu_mem : reMu.Mem E.muC.re) (himMu_mem : imMu.Mem E.muC.im)
    (hrV_mem : rV.Mem E.RVal) (htauK_mem : tauK.Mem (1 / (E.k : ℝ) / E.v))
    (hw0Re_mem : w0Re.Mem E.w0C.re) (hw0Im_mem : w0Im.Mem E.w0C.im) (hw0Sq_mem : w0Sq.Mem (‖E.w0C‖ ^ 2))
    (hpIv_mem : pIv.Mem E.PVal) (hscaleV_mem : scaleV.Mem (E.vm / E.v))
    (hq0Hi : E.Q0 ≤ (q0Hi : ℝ) / SReal) (hremVarHi : E.remVar ≤ (remVarHi : ℝ) / SReal)
    (hK_le : E.KVal ≤ (kHi : ℝ) / SReal) :
    ∀ {m2Mode : Int},
    let wSubBase := max 0 (ivDivPos (ivSub v (ivMul th tIv)) rIv).lo
    let wSubLo := (ivMul (ivPt wSubBase) (ivPt invK.lo)).lo
    let minHtHi := min th.hi (SC / 2)
    let tTermHi := (ivDivPos (ivMul twoIv (ivMul (ivPt minHtHi) (ivPt tIv.hi))) rIv).hi
    let m2Hi := selectM2Hi m2Mode s.hi q0Hi remVarHi v.hi wSubLo tTermHi mNorm gamM vM
    let rhyRe := ivSub rV (ivMul h yRe)
    let rhyIm := ivNeg (ivMul h yIm)
    let dSqLo := max 0 (ivAdd (ivSq rhyRe) (ivSq rhyIm)).lo
    let sig2Hi := max 0 (ivMul (ivSub oneIv z) pIv).hi
    let radArgHi := max 0 (m2Hi - (ivMul (ivSq (ivPt v.lo)) (ivPt dSqLo)).lo)
    let bUHi := (ivMul tauK (ivMul s qIv)).hi
    let gamV := ivMul gam v
    0 < gamV.lo →
    let bHi := (ivDivPos (ivMul scaleV (ivPt (ivSqrtHi (ivMul (ivPt sig2Hi) (ivPt radArgHi))))) gamV).hi + bUHi
    let fac1 := ivDivPos (ivMul scaleV rIv) gam
    let c1Re := ivMul fac1 (ivSub (ivMul reMu rhyRe) (ivMul imMu rhyIm))
    let c1Im := ivMul fac1 (ivAdd (ivMul reMu rhyIm) (ivMul imMu rhyRe))
    let c2Re := ivMul h w0Re
    let c2Im := ivMul h w0Im
    let r2Hi := ivSqrtHi (ivClampNN (ivMul (ivSub oneIv (ivSq h)) (ivSub q2Iv w0Sq)))
    c1Re.Mem E.c1C.re ∧ c1Im.Mem E.c1C.im ∧ c2Re.Mem E.c2C.re ∧ c2Im.Mem E.c2C.im ∧
      ‖E.mC - E.c1C‖ ≤ (bHi : ℝ) / SReal + ((kHi : ℝ) / SReal) * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2) ∧
      ‖E.mC - E.c2C‖ ≤ (r2Hi : ℝ) / SReal := by
  intro m2Mode wSubBase wSubLo minHtHi tTermHi m2Hi rhyRe rhyIm dSqLo sig2Hi radArgHi bUHi gamV hgamV
  have hwSubBase_le : (wSubBase : ℝ) / SReal ≤ max 0 ((E.v - E.th * E.t) / rVal) :=
    int_max0_div_le (le_max_left _ _)
      (le_trans (ivDivPos_mem (ivSub_mem hv (ivMul_mem hth ht)) rIv_mem (by unfold rIv rLo; norm_num)).1 (le_max_right _ _))
  have hwSubLo_le : (wSubLo : ℝ) / SReal ≤ max 0 ((E.v - E.th * E.t) / rVal) * (1 / (E.k : ℝ)) := by
    have h1 := (ivMul_mem (ivPt_mem wSubBase) (ivPt_mem invK.lo)).1
    have h2 := mul_le_mul hwSubBase_le hinvK.1 (div_nonneg (by exact_mod_cast hinvK_lo_nn) SReal_pos.le) (le_max_left _ _); linarith
  have hminHt_le : min (1 / 2 : ℝ) E.th ≤ (minHtHi : ℝ) / SReal := by
    dsimp only [minHtHi]; by_cases hm : th.hi ≤ SC / 2
    · rw [min_eq_left hm]; exact le_trans (min_le_right _ _) hth.2
    · rw [min_eq_right (le_of_not_ge hm)]
      have : ((SC / 2 : Int) : ℝ) / SReal = 1 / 2 := by unfold SReal SC; norm_num
      rw [this]; exact min_le_left _ _
  have htTerm_le : 2 * min (1 / 2 : ℝ) E.th * E.t / rVal ≤ (tTermHi : ℝ) / SReal := by
    have hprod : 2 * min (1 / 2 : ℝ) E.th * E.t ≤ 2 * (((minHtHi : ℝ) / SReal) * ((tIv.hi : ℝ) / SReal)) := by
      have hm_nn : 0 ≤ min (1 / 2 : ℝ) E.th := le_min (by norm_num) E.th_mem.1
      have := mul_le_mul hminHt_le ht.2 E.t_pos.le (le_trans hm_nn hminHt_le); linarith
    have h1 := (ivDivPos_mem (ivMul_mem twoIv_mem (ivMul_mem (ivPt_mem minHtHi) (ivPt_mem tIv.hi))) rIv_mem
      (by unfold rIv rLo; norm_num)).2
    exact le_trans (div_le_div_of_nonneg_right hprod rVal_pos.le) h1
  have hm2Hi := E.selectM2Hi_sound (m2Mode := m2Mode) hs.2 hq0Hi hremVarHi hv.2 hwSubLo_le htTerm_le hmNorm hgamM hvM
  have hrhyRe_mem : rhyRe.Mem ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC).re := by
    rw [show ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC).re = E.RVal - E.hVal * E.yC.re by
      simp [Complex.sub_re, Complex.mul_re]]
    exact ivSub_mem hrV_mem (ivMul_mem hh hyRe)
  have hrhyIm_mem : rhyIm.Mem ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC).im := by
    rw [show ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC).im = -(E.hVal * E.yC.im) by
      simp [Complex.sub_im, Complex.mul_im]]
    exact ivNeg_mem (ivMul_mem hh hyIm)
  have hdSq_le : (dSqLo : ℝ) / SReal ≤ ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2 :=
    int_max0_div_le (sq_nonneg _) (ivAddSq_mem_norm_sq hrhyRe_mem hrhyIm_mem).1
  have hsig2_le : E.sig2 ≤ (sig2Hi : ℝ) / SReal := by
    have h1 := ivMul_mem (ivSub_mem oneIv_mem hz) hpIv_mem
    have hsig_nn : 0 ≤ E.sig2 := by unfold sig2; linarith [pow_le_pow_left₀ (norm_nonneg _) E.norm_dC_le 2]
    rw [E.sig2_eq]; exact le_trans h1.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) _) SReal_pos.le)
  have hradArg_le : max 0 ((m2Hi : ℝ) / SReal - E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2) ≤
      (radArgHi : ℝ) / SReal := by
    have hvv : ((v.lo : ℝ) / SReal) ^ 2 ≤ E.v ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (by exact_mod_cast hv_pos.le) SReal_pos.le) hv.1 2
    have hd_nn : 0 ≤ (dSqLo : ℝ) / SReal := div_nonneg (by exact_mod_cast le_max_left (0 : Int) _) SReal_pos.le
    have hvd_le : ((ivMul (ivSq (ivPt v.lo)) (ivPt dSqLo)).lo : ℝ) / SReal ≤
        E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2 := by
      have h1 := (ivMul_mem (ivSq_mem (ivPt_mem v.lo)) (ivPt_mem dSqLo)).1
      have h2 := mul_le_mul hvv hdSq_le hd_nn (sq_nonneg E.v); rw [sq] at h2; linarith
    dsimp only [radArgHi]; rw [max_le_iff]; refine ⟨div_nonneg (by exact_mod_cast le_max_left (0 : Int) _) SReal_pos.le, ?_⟩
    have hge : ((m2Hi - (ivMul (ivSq (ivPt v.lo)) (ivPt dSqLo)).lo : Int) : ℝ) / SReal ≤
        ((max 0 (m2Hi - (ivMul (ivSq (ivPt v.lo)) (ivPt dSqLo)).lo) : Int) : ℝ) / SReal :=
      div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) _) SReal_pos.le
    rw [Int.cast_sub, sub_div] at hge; linarith
  have hsig_nn : 0 ≤ E.sig2 := by unfold sig2; linarith [pow_le_pow_left₀ (norm_nonneg _) E.norm_dC_le 2]
  have hprod_le : E.sig2 * max 0 ((m2Hi : ℝ) / SReal - E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2) ≤
      ((sig2Hi : ℝ) / SReal) * ((radArgHi : ℝ) / SReal) :=
    mul_le_mul hsig2_le hradArg_le (le_max_left _ _) (le_trans hsig_nn hsig2_le)
  have hsqrt_le : Real.sqrt (E.sig2 * max 0 ((m2Hi : ℝ) / SReal - E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2)) ≤
      (ivSqrtHi (ivMul (ivPt sig2Hi) (ivPt radArgHi)) : ℝ) / SReal := by
    have hr_nn : 0 ≤ ((sig2Hi : ℝ) / SReal) * ((radArgHi : ℝ) / SReal) :=
      le_trans (mul_nonneg hsig_nn (le_max_left _ _)) hprod_le
    exact le_trans (Real.sqrt_le_sqrt hprod_le) (ivSqrtNN_mem_of_nonneg (ivMul_mem (ivPt_mem sig2Hi) (ivPt_mem radArgHi)) hr_nn).2
  have hbU_le : (E.s / ((E.k : ℝ) * E.v)) * qVal ≤ (bUHi : ℝ) / SReal := by
    rw [show E.s / ((E.k : ℝ) * E.v) * qVal = (1 / (E.k : ℝ) / E.v) * (E.s * qVal) by ring]
    exact (ivMul_mem htauK_mem (ivMul_mem hs qIv_mem)).2
  have hbM_le : (E.vm / E.v) * (Real.sqrt (E.sig2 * max 0 ((m2Hi : ℝ) / SReal - E.v ^ 2 * ‖(E.RVal : ℂ) - (E.hVal : ℂ) * E.yC‖ ^ 2)) / (E.gam * E.v)) ≤
      ((ivDivPos (ivMul scaleV (ivPt (ivSqrtHi (ivMul (ivPt sig2Hi) (ivPt radArgHi))))) gamV).hi : ℝ) / SReal := by
    have h1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsqrt_le (mul_pos E.gam_pos E.v_pos).le) (div_nonneg E.vm_pos.le E.v_pos.le)
    have h2 := (ivDivPos_mem (ivMul_mem hscaleV_mem (ivPt_mem (ivSqrtHi (ivMul (ivPt sig2Hi) (ivPt radArgHi))))) (ivMul_mem hgam hv) hgamV).2
    rw [show (E.vm / E.v) * (((ivSqrtHi (ivMul (ivPt sig2Hi) (ivPt radArgHi)) : ℝ) / SReal) / (E.gam * E.v)) =
        ((E.vm / E.v) * ((ivSqrtHi (ivMul (ivPt sig2Hi) (ivPt radArgHi)) : ℝ) / SReal)) / (E.gam * E.v) by ring] at h1
    exact le_trans h1 h2
  have hd1 := E.disk1_containment hm2Hi
  have hS1 : ‖E.mC - E.c1C‖ ≤
      (((ivDivPos (ivMul scaleV (ivPt (ivSqrtHi (ivMul (ivPt sig2Hi) (ivPt radArgHi))))) gamV).hi + bUHi : Int) : ℝ) / SReal +
        ((kHi : ℝ) / SReal) * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2) := by
    have hq2m_nn : 0 ≤ qVal ^ 2 - ‖E.mC‖ ^ 2 := by linarith [pow_le_pow_left₀ (norm_nonneg _) E.norm_mC_le 2]
    have hK_mul := mul_le_mul_of_nonneg_left hK_le (Real.sqrt_nonneg (qVal ^ 2 - ‖E.mC‖ ^ 2))
    rw [Int.cast_add, add_div]; linarith
  have hfac1_mem : (ivDivPos (ivMul scaleV rIv) gam).Mem (E.vm / E.v * (rVal / E.gam)) := by
    rw [show E.vm / E.v * (rVal / E.gam) = (E.vm / E.v * rVal) / E.gam by ring]
    exact ivDivPos_mem (ivMul_mem hscaleV_mem rIv_mem) hgam hgam_pos
  have hsq2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    rw [eq_comm, inv_eq_one_div, div_eq_div_iff (by positivity) (by norm_num)]
    linarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hc1Re_mem : (ivMul (ivDivPos (ivMul scaleV rIv) gam) (ivSub (ivMul reMu rhyRe) (ivMul imMu rhyIm))).Mem E.c1C.re := by
    rw [show E.c1C.re = (E.vm / E.v * (rVal / E.gam)) * (E.muC.re * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC).re -
        E.muC.im * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC).im) by
      unfold c1C; simp [Complex.mul_re, hsq2]; ring]
    exact ivMul_mem hfac1_mem (ivSub_mem (ivMul_mem hreMu_mem hrhyRe_mem) (ivMul_mem himMu_mem hrhyIm_mem))
  have hc1Im_mem : (ivMul (ivDivPos (ivMul scaleV rIv) gam) (ivAdd (ivMul reMu rhyIm) (ivMul imMu rhyRe))).Mem E.c1C.im := by
    rw [show E.c1C.im = (E.vm / E.v * (rVal / E.gam)) * (E.muC.re * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC).im +
        E.muC.im * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC).re) by
      unfold c1C; simp [Complex.mul_im, hsq2]; ring]
    exact ivMul_mem hfac1_mem (ivAdd_mem (ivMul_mem hreMu_mem hrhyIm_mem) (ivMul_mem himMu_mem hrhyRe_mem))
  have hc2Re_mem : (ivMul h w0Re).Mem E.c2C.re := by
    rw [show E.c2C.re = E.hVal * E.w0C.re by unfold c2C; simp [Complex.mul_re]]; exact ivMul_mem hh hw0Re_mem
  have hc2Im_mem : (ivMul h w0Im).Mem E.c2C.im := by
    rw [show E.c2C.im = E.hVal * E.w0C.im by unfold c2C; simp [Complex.mul_im]]; exact ivMul_mem hh hw0Im_mem
  have hr2_nn : 0 ≤ (1 - E.hVal ^ 2) * (qVal ^ 2 - ‖E.w0C‖ ^ 2) := by
    have hh0 : 0 ≤ E.hVal := div_nonneg (norm_nonneg E.UC) E.V_pos.le
    have hh1 : E.hVal ≤ 1 := E.hVal_bounds.2.1
    exact mul_nonneg (by nlinarith)
      (by linarith [pow_le_pow_left₀ (norm_nonneg _) E.disk2_containment.1 2])
  have hr2_mem : (ivClampNN (ivMul (ivSub oneIv (ivSq h)) (ivSub q2Iv w0Sq))).Mem ((1 - E.hVal ^ 2) * (qVal ^ 2 - ‖E.w0C‖ ^ 2)) := by
    have h1 := ivClampNN_mem (ivMul_mem (ivSub_mem oneIv_mem (ivSq_mem hh)) (ivSub_mem q2Iv_mem hw0Sq_mem))
    rw [← sq, max_eq_right hr2_nn] at h1; exact h1
  have hS2 : ‖E.mC - E.c2C‖ ≤ (ivSqrtHi (ivClampNN (ivMul (ivSub oneIv (ivSq h)) (ivSub q2Iv w0Sq))) : ℝ) / SReal := by
    have h1 := E.disk2_containment.2
    have h2 := (ivSqrtNN_mem_of_nonneg hr2_mem hr2_nn).2
    exact le_trans h1 h2
  exact ⟨hc1Re_mem, hc1Im_mem, hc2Re_mem, hc2Im_mem, hS1, hS2⟩

end EscapeData

lemma applyMerges_sound {x0 x1 x2 x3 x4 x5 x6 : ℝ} :
    ∀ (ds : List Nat) (stk stk' : List Box7),
      (∀ b ∈ stk, ¬ b.Mem x0 x1 x2 x3 x4 x5 x6) →
      applyMerges stk ds = some stk' →
      ∀ b ∈ stk', ¬ b.Mem x0 x1 x2 x3 x4 x5 x6
  | [], stk, stk', hinv, h => by simp only [applyMerges, Option.some.injEq] at h; rwa [← h]
  | _ :: _, [], _, _, h => by simp [applyMerges] at h
  | _ :: _, [_], _, _, h => by simp [applyMerges] at h
  | d :: ds, r :: l :: rest, stk', hinv, h => by
      unfold applyMerges at h; dsimp only at h; set p := unsplitBox l d
      by_cases hcond : (decide (d < 7) && (l == splitLeft p d) && (r == splitRight p d)) = true
      · rw [hcond] at h; simp only [↓reduceIte] at h
        rw [Bool.and_eq_true, Bool.and_eq_true] at hcond
        have hd : d < 7 := of_decide_eq_true hcond.1.1
        have hl : l = splitLeft p d := beq_iff_eq.mp hcond.1.2
        have hr : r = splitRight p d := beq_iff_eq.mp hcond.2
        have hp : ¬ p.Mem x0 x1 x2 x3 x4 x5 x6 := fun hpm => by
          rcases box7_split hd hpm with hlm | hrm
          · exact hinv l (by simp) (hl ▸ hlm)
          · exact hinv r (by simp) (hr ▸ hrm)
        have hinv' : ∀ b ∈ p :: rest, ¬ b.Mem x0 x1 x2 x3 x4 x5 x6 := fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hp
          · exact hinv b (by simp [hb'])
        exact applyMerges_sound ds (p :: rest) stk' hinv' h
      · have hf : (decide (d < 7) && (l == splitLeft p d) && (r == splitRight p d)) = false := Bool.eq_false_iff.mpr hcond
        rw [hf] at h; simp at h

end C42a
