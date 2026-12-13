module

public import TuranPowerSum.Stage2DisksAndRules


@[expose] public section

namespace C42a

open scoped BigOperators

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

lemma checkRule3_contradiction {c1Re c1Im c2Re c2Im : Iv} {kHi r2Hi bHi er ei mr mi : Int}
    (hc1Re : c1Re.Mem E.c1C.re) (hc1Im : c1Im.Mem E.c1C.im)
    (hc2Re : c2Re.Mem E.c2C.re) (hc2Im : c2Im.Mem E.c2C.im)
    (hK_nn : 0 ≤ (kHi : ℝ) / SReal)
    (hS1 : ‖E.mC - E.c1C‖ ≤ (bHi : ℝ) / SReal + ((kHi : ℝ) / SReal) * Real.sqrt (qVal ^ 2 - ‖E.mC‖ ^ 2))
    (hS2 : ‖E.mC - E.c2C‖ ≤ (r2Hi : ℝ) / SReal)
    (hchk : checkRule3 c1Re c1Im c2Re c2Im kHi r2Hi bHi er ei mr mi = true) :
    False := by
  unfold checkRule3 at hchk; simp only [forceIv_eq] at hchk
  set eRawRe := ivConst er 10000; set eRawIm := ivConst ei 10000
  set enSq := ivAdd (ivSq eRawRe) (ivSq eRawIm)
  rcases guard_pos_lo hchk with ⟨henSq, hchk⟩
  set en := ivSqrtNN enSq; rcases guard_pos_lo hchk with ⟨hen, hchk⟩
  set eRe := ivDivPos eRawRe en; set eIm := ivDivPos eRawIm en
  set m0Re := ivConst mr 10000; set m0Im := ivConst mi 10000
  set s0Sq := ivSub q2Iv (ivAdd (ivSq m0Re) (ivSq m0Im))
  rcases guard_pos_lo hchk with ⟨hs0Sq, hchk⟩
  set s0 := ivSqrtNN s0Sq; rcases guard_pos_lo hchk with ⟨hs0, hchk⟩
  set eRaw : ℂ := ⟨(er : ℝ) / 10000, (ei : ℝ) / 10000⟩
  have heRR : eRawRe.Mem eRaw.re := by simpa [eRawRe, eRaw] using ivConst_mem er 10000 (by norm_num)
  have heRI : eRawIm.Mem eRaw.im := by simpa [eRawIm, eRaw] using ivConst_mem ei 10000 (by norm_num)
  have henSqM := ivAddSq_mem_norm_sq heRR heRI
  have heP : 0 < ‖eRaw‖ := by have := pos_of_mem_lo_pos henSqM henSq; nlinarith [norm_nonneg eRaw]
  have henM : en.Mem ‖eRaw‖ := by simpa [Real.sqrt_sq (norm_nonneg eRaw)] using ivSqrtNN_mem_of_nonneg henSqM (sq_nonneg _)
  set e : ℂ := eRaw / (‖eRaw‖ : ℂ)
  have heN : ‖e‖ = 1 := by dsimp only [e]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg heP.le, div_self heP.ne']
  have heRM : eRe.Mem e.re := by rw [show e.re = eRaw.re / ‖eRaw‖ by dsimp only [e]; rw [Complex.div_ofReal_re]]; exact ivDivPos_mem heRR henM hen
  have heIM : eIm.Mem e.im := by rw [show e.im = eRaw.im / ‖eRaw‖ by dsimp only [e]; rw [Complex.div_ofReal_im]]; exact ivDivPos_mem heRI henM hen
  set m0 : ℂ := ⟨(mr : ℝ) / 10000, (mi : ℝ) / 10000⟩
  have hmR : m0Re.Mem m0.re := by simpa [m0Re, m0] using ivConst_mem mr 10000 (by norm_num)
  have hmI : m0Im.Mem m0.im := by simpa [m0Im, m0] using ivConst_mem mi 10000 (by norm_num)
  have hs0SqM := ivSub_mem q2Iv_mem (ivAddSq_mem_norm_sq hmR hmI)
  have hs0P : 0 < qVal ^ 2 - ‖m0‖ ^ 2 := pos_of_mem_lo_pos hs0SqM hs0Sq
  have hm0_lt : ‖m0‖ < qVal := lt_of_pow_lt_pow_left₀ 2 (by unfold qVal; norm_num) (by linarith)
  set ks := ivDivPos (ivPt kHi) s0
  have hksM := ivDivPos_mem (ivPt_mem kHi) (ivSqrtNN_mem_of_nonneg hs0SqM hs0P.le) hs0
  set w : ℂ := e - (((kHi : ℝ) / SReal / Real.sqrt (qVal ^ 2 - ‖m0‖ ^ 2) : ℝ) : ℂ) * m0
  set wRe := ivSub eRe (ivMul ks m0Re); set wIm := ivSub eIm (ivMul ks m0Im)
  have hwR : wRe.Mem w.re := by rw [show w.re = e.re - ((kHi : ℝ) / SReal / Real.sqrt (qVal ^ 2 - ‖m0‖ ^ 2)) * m0.re by dsimp only [w]; simp [Complex.sub_re, Complex.mul_re]]; exact ivSub_mem heRM (ivMul_mem hksM hmR)
  have hwI : wIm.Mem w.im := by rw [show w.im = e.im - ((kHi : ℝ) / SReal / Real.sqrt (qVal ^ 2 - ‖m0‖ ^ 2)) * m0.im by dsimp only [w]; simp [Complex.sub_im, Complex.mul_im]]; exact ivSub_mem heIM (ivMul_mem hksM hmI)
  set wAbsHi := ivSqrtHi (ivAdd (ivSq wRe) (ivSq wIm))
  have ht1M : (ivAdd (ivMul c1Re eRe) (ivMul c1Im eIm)).Mem (E.c1C * star e).re := by
    rw [show (E.c1C * star e).re = E.c1C.re * e.re + E.c1C.im * e.im by simp [Complex.mul_re]]; exact ivAdd_mem (ivMul_mem hc1Re heRM) (ivMul_mem hc1Im heIM)
  have ht2M : (ivAdd (ivMul c2Re wRe) (ivMul c2Im wIm)).Mem (E.c2C * star w).re := by
    rw [show (E.c2C * star w).re = E.c2C.re * w.re + E.c2C.im * w.im by simp [Complex.mul_re]]; exact ivAdd_mem (ivMul_mem hc2Re hwR) (ivMul_mem hc2Im hwI)
  have hkqM : (ivMul ks q2Iv).Mem (((kHi : ℝ) / SReal / Real.sqrt ((12583 / 25000 : ℝ) ^ 2 - ‖m0‖ ^ 2)) * ((12583 : ℝ) / 25000) ^ 2) :=
    ivMul_mem hksM q2Iv_mem
  have hr2w : ((r2Hi : ℝ) / SReal) * ‖w‖ ≤ ((ivMul (ivPt r2Hi) (ivPt wAbsHi)).hi : ℝ) / SReal := by
    have h1 := mul_le_mul_of_nonneg_left (norm_le_ivSqrtHi hwR hwI) (le_trans (norm_nonneg _) hS2)
    linarith [(ivMul_mem (ivPt_mem r2Hi) (ivPt_mem wAbsHi)).2]
  have hr3 : (E.c1C * star e).re - (E.c2C * star w).re -
      ((kHi : ℝ) / SReal / Real.sqrt ((12583 / 25000 : ℝ) ^ 2 - ‖m0‖ ^ 2)) * ((12583 : ℝ) / 25000) ^ 2 -
      ((r2Hi : ℝ) / SReal) * ‖w‖ - (bHi : ℝ) / SReal ≤ 0 := by
    have h := rule3_no_common_point E.norm_mC_le hK_nn hS1 hS2 heN hm0_lt
    dsimp only at h; dsimp only [w] at h ⊢; unfold qVal at h ⊢; exact h
  have hphiR : (0 : ℝ) < (((ivAdd (ivMul c1Re eRe) (ivMul c1Im eIm)).lo - (ivAdd (ivMul c2Re wRe) (ivMul c2Im wIm)).hi -
      (ivMul ks q2Iv).hi - (ivMul (ivPt r2Hi) (ivPt wAbsHi)).hi - bHi : Int) : ℝ) / SReal :=
    div_pos (by exact_mod_cast of_decide_eq_true hchk) SReal_pos
  simp only [Int.cast_sub, sub_div] at hphiR; linarith [ht1M.1, ht2M.2, hkqM.2, hr2w, hr3]

private lemma checkLeafStage2_disks {tIv s v invK th z h yIm yRe vM mNorm gam gamM
    reMu imMu rV tauK w0Re w0Im w0Sq pIv scaleV : Iv}
    {q0Hi remVarHi kHi rule m2Mode er ei mr mi : Int}
    (hinvK0 : 0 ≤ invK.lo) (hvP : 0 < v.lo) (hgP : 0 < gam.lo)
    (ht : tIv.Mem E.t) (hs : s.Mem E.s) (hv : v.Mem E.v)
    (hiK : invK.Mem (1 / (E.k : ℝ))) (hth : th.Mem E.th) (hz : z.Mem E.zParam)
    (hh : h.Mem E.hVal) (hyI : yIm.Mem E.yC.im) (hyR : yRe.Mem E.yC.re)
    (hvM : vM.Mem E.vm) (hmN : mNorm.Mem E.mNorm) (hg : gam.Mem E.gam) (hgM : gamM.Mem E.gamM)
    (hrM : reMu.Mem E.muC.re) (hiM : imMu.Mem E.muC.im) (hrV : rV.Mem E.RVal) (htK : tauK.Mem (1 / (E.k : ℝ) / E.v))
    (hw0R : w0Re.Mem E.w0C.re) (hw0I : w0Im.Mem E.w0C.im) (hw0S : w0Sq.Mem (‖E.w0C‖ ^ 2))
    (hpIv : pIv.Mem E.PVal) (hscV : scaleV.Mem (E.vm / E.v))
    (hq0 : E.Q0 ≤ (q0Hi : ℝ) / SReal) (hrem : E.remVar ≤ (remVarHi : ℝ) / SReal)
    (hK : E.KVal ≤ (kHi : ℝ) / SReal) (hK0 : 0 ≤ (kHi : ℝ) / SReal)
    (hchk : checkStage2Disks tIv s v invK th z h yIm yRe vM mNorm gam gamM
      reMu imMu rV tauK w0Re w0Im w0Sq pIv scaleV q0Hi remVarHi kHi rule m2Mode er ei mr mi = true) :
    False := by
  unfold checkStage2Disks at hchk; simp only [forceIv_eq, forceInt_eq] at hchk
  rcases guard_pos_lo hchk with ⟨hgV, hchk⟩
  obtain ⟨hc1R, hc1I, hc2R, hc2I, hS1, hS2⟩ :=
    E.checkLeafStage2_disks_setup hinvK0 hvP hgP ht hs hv hiK hth hz hh hyI hyR
      hvM hmN hg hgM hrM hiM hrV htK hw0R hw0I hw0S hpIv hscV hq0 hrem hK hgV
  by_cases h2 : (rule == 2) = true
  · simp only [h2, ↓reduceIte] at hchk; exact E.checkRule2_contradiction hc1R hc1I hc2R hc2I hK0 hS1 hS2 hchk
  · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases h3 : (rule == 3) = true
    · simp only [h3, ↓reduceIte] at hchk; exact E.checkRule3_contradiction hc1R hc1I hc2R hc2I hK0 hS1 hS2 hchk
    · simp only [h3, Bool.false_eq_true, ↓reduceIte, Bool.false_eq_true] at hchk

lemma checkLeafStage2_sound {tIv s v invK th z uRe h yIm yRe vM mNorm gam gamM : Iv}
    {rule m2Mode er ei mr mi : Int} {uReR : ℝ}
    (ht0 : 0 ≤ tIv.lo) (hi0 : 0 ≤ invK.lo) (hvP : 0 < v.lo) (hgP : 0 < gam.lo)
    (ht : tIv.Mem E.t) (hs : s.Mem E.s) (hv : v.Mem E.v)
    (hiK : invK.Mem (1 / (E.k : ℝ))) (hth : th.Mem E.th) (hz : z.Mem E.zParam)
    (huR : uRe.Mem uReR) (huB : -1 ≤ uReR ∧ uReR ≤ 1)
    (hmuR : E.muC.re = (E.s + uReR * Real.sqrt (2 * E.zParam * E.PVal)) / (2 * rVal))
    (hmuI : E.muC.im = Real.sqrt ((E.s - uReR * Real.sqrt (2 * E.zParam * E.PVal)) ^ 2 / 2 + 2 * (1 - uReR ^ 2) * (E.zParam * E.PVal)))
    (hh : h.Mem E.hVal) (hyI : yIm.Mem E.yC.im) (hyR : yRe.Mem E.yC.re)
    (hvM : vM.Mem E.vm) (hmN : mNorm.Mem E.mNorm) (hg : gam.Mem E.gam) (hgM : gamM.Mem E.gamM)
    (hchk : checkLeafStage2 tIv s v invK th z uRe h yIm yRe vM mNorm gam gamM rule m2Mode er ei mr mi = true) :
    False := by
  unfold checkLeafStage2 at hchk; simp only [forceIv_eq, forceInt_eq] at hchk
  set thD := max 0 (ivSub th invK).lo
  have hthD : (thD : ℝ) / SReal ≤ max 0 (E.th - 1 / (E.k : ℝ)) :=
    int_max0_div_le (le_max_left _ _) (le_trans (ivSub_mem hth hiK).1 (le_max_right _ _))
  set subL := (ivMul twoQ2Iv (ivMul onePlusRIv (ivMul (ivPt thD) (ivPt tIv.lo)))).lo
  have hsubL : (subL : ℝ) / SReal ≤ 2 * qVal ^ 2 * (1 + rVal) * max 0 (E.th - 1 / (E.k : ℝ)) * E.t := by
    have h1 := (ivMul_mem twoQ2Iv_mem (ivMul_mem onePlusRIv_mem (ivMul_mem (ivPt_mem thD) (ivPt_mem tIv.lo)))).1
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul hthD ht.1 (div_nonneg (by exact_mod_cast ht0) SReal_pos.le) (le_max_left _ _))
      (by positivity [rVal_pos] : 0 ≤ 2 * qVal ^ 2 * (1 + rVal))
    linarith
  set Q0ap := 2 * xiVal * E.vm + 2 * (1 - 1 / (E.k : ℝ)) * E.t - (subL : ℝ) / SReal
  have hQ0ap : E.Q0 ≤ Q0ap := by unfold EscapeData.Q0; dsimp only [Q0ap]; linarith
  set q0R := ivSub (ivAdd (ivMul twoIv (ivMul xiIv vM)) (ivMul twoIv (ivMul (ivSub oneIv invK) tIv))) (ivPt subL)
  have hq0RM : q0R.Mem Q0ap := by
    convert ivSub_mem (ivAdd_mem (ivMul_mem twoIv_mem (ivMul_mem xiIv_mem hvM))
      (ivMul_mem twoIv_mem (ivMul_mem (ivSub_mem oneIv_mem hiK) ht))) (ivPt_mem subL) using 1
    dsimp only [Q0ap]; unfold xiVal qVal; ring
  set remN := ivSub q0R (ivMul (ivSq (ivSub gamM rIv)) vM)
  have hremNM : remN.Mem (Q0ap - (E.gamM - rVal) ^ 2 * E.vm) := by
    convert ivSub_mem hq0RM (ivMul_mem (ivSq_mem (ivSub_mem hgM rIv_mem)) hvM) using 1; ring
  have hremap : E.remNum ≤ Q0ap - (E.gamM - rVal) ^ 2 * E.vm := by unfold EscapeData.remNum; linarith
  by_cases hr0 : (rule == 0) = true
  · simp only [hr0, ↓reduceIte] at hchk
    have hltR : (remN.hi : ℝ) / SReal < 0 := div_neg_of_neg_of_pos (by exact_mod_cast of_decide_eq_true hchk) SReal_pos
    linarith [E.remNum_nonneg, hremap, hremNM.2]
  · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hchk
    set q0H := max 0 q0R.hi; set remVH := max 0 (ivDivPos remN v).hi; set scV := ivDivPos vM v
    have hq0H : E.Q0 ≤ (q0H : ℝ) / SReal :=
      le_trans hQ0ap (le_trans hq0RM.2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) q0R.hi) SReal_pos.le))
    have hremVH : E.remVar ≤ (remVH : ℝ) / SReal :=
      le_trans (div_le_div_of_nonneg_right hremap E.v_pos.le)
        (le_trans (ivDivPos_mem hremNM hv hvP).2 (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (0 : Int) _) SReal_pos.le))
    have hscVM := ivDivPos_mem hvM hv hvP
    set kHi := (ivDivPos (ivMul scV (ivPt (ivSqrtHi (ivPt remVH)))) gam).hi
    have h1 : E.KVal ≤ (E.vm / E.v) * ((ivSqrtHi (ivPt remVH) : ℝ) / SReal) / E.gam := by
      unfold EscapeData.KVal
      have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (ivSqrtHi_pt_ge E.remVar_nonneg hremVH) E.gam_pos.le) (div_nonneg E.vm_pos.le E.v_pos.le)
      linarith [show (E.vm / E.v) * ((ivSqrtHi (ivPt remVH) : ℝ) / SReal) / E.gam = (E.vm / E.v) * (((ivSqrtHi (ivPt remVH) : ℝ) / SReal) / E.gam) by ring]
    have hK : E.KVal ≤ (kHi : ℝ) / SReal := le_trans h1 (ivDivPos_mem (ivMul_mem hscVM (ivPt_mem (ivSqrtHi (ivPt remVH)))) hg hgP).2
    have hK0 : 0 ≤ (kHi : ℝ) / SReal := le_trans (by unfold EscapeData.KVal; positivity [E.vm_pos, E.v_pos, E.gam_pos]) hK
    set pIv := ivClampNN (ivSub q2Iv (ivDivPos (ivSq s) twoIv))
    have hpM : pIv.Mem E.PVal := by
      simpa [show max 0 (qVal ^ 2 - E.s * E.s / 2) = E.PVal by rw [← sq]; exact max_eq_right E.PVal_pos.le] using
        ivClampNN_mem (ivSub_mem q2Iv_mem (ivDivPos_mem (ivSq_mem hs) twoIv_mem (by unfold twoIv SC; norm_num)))
    set zP := ivMul z pIv; have hzPM := ivMul_mem hz hpM; set sq2zP := ivSqrtNN (ivMul twoIv zP)
    have hsq2M : sq2zP.Mem (Real.sqrt (2 * E.zParam * E.PVal)) := by
      simpa [mul_assoc] using ivSqrtNN_mem_of_nonneg (ivMul_mem twoIv_mem hzPM) (by positivity [E.zParam_mem.1, E.PVal_pos])
    set uSq := ivMul uRe sq2zP; have huSqM := ivMul_mem huR hsq2M; set reMu := ivDivPos (ivAdd s uSq) twoRIv
    have hrM : reMu.Mem E.muC.re := by rw [hmuR]; exact ivDivPos_mem (ivAdd_mem hs huSqM) twoRIv_mem (by unfold twoRIv; norm_num)
    set imMu := ivSqrtNN (ivAdd (ivDivPos (ivSq (ivSub s uSq)) twoIv) (ivMul twoIv (ivMul (ivClampNN (ivSub oneIv (ivSq uRe))) zP)))
    have hiM : imMu.Mem E.muC.im := by
      rw [hmuI]
      have hrad := ivAdd_mem (ivDivPos_mem (ivSq_mem (ivSub_mem hs huSqM)) twoIv_mem (by unfold twoIv SC; norm_num))
        (ivMul_mem twoIv_mem (ivMul_mem (ivClampNN_mem (ivSub_mem oneIv_mem (ivSq_mem huR))) hzPM))
      rw [show max 0 (1 - uReR * uReR) = 1 - uReR ^ 2 by rw [← sq]; exact max_eq_right (by nlinarith [huB.1, huB.2]), ← sq] at hrad
      exact ivSqrtNN_mem_of_nonneg (by simpa [mul_assoc] using hrad) (by
        have : 0 ≤ 1 - uReR ^ 2 := by nlinarith [huB.1, huB.2]
        positivity [E.zParam_mem.1, E.PVal_pos])
    set rV := ivDivPos s v; have hrVM := ivDivPos_mem hs hv hvP; set tauK := ivDivPos invK v; have htKM := ivDivPos_mem hiK hv hvP
    set srR := ivSub s (ivMul rIv reMu); set srI := ivNeg (ivMul rIv imMu)
    have hdiv_y : E.yC / ((E.k : ℂ) * (E.v : ℂ)) = ((1 / (E.k : ℝ) / E.v : ℝ) : ℂ) * E.yC := by
      have hkC : (E.k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := E.hk2; omega)
      have hvC : (E.v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.v_pos.ne'; push_cast; field_simp [hkC, hvC]
    set w0R := ivSub (ivSub (ivMul twoIv h) (ivMul rV yRe)) (ivMul tauK (ivSub (ivMul yRe srR) (ivMul yIm srI)))
    set w0I := ivSub (ivNeg (ivMul rV yIm)) (ivMul tauK (ivAdd (ivMul yIm srR) (ivMul yRe srI)))
    have hw0RM : w0R.Mem E.w0C.re := by
      convert ivSub_mem (ivSub_mem (ivMul_mem twoIv_mem hh) (ivMul_mem hrVM hyR))
        (ivMul_mem htKM (ivSub_mem (ivMul_mem hyR (ivSub_mem hs (ivMul_mem rIv_mem hrM))) (ivMul_mem hyI (ivNeg_mem (ivMul_mem rIv_mem hiM))))) using 1
      unfold EscapeData.w0C EscapeData.RVal; rw [hdiv_y]
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
      rw [show (Real.sqrt 2)⁻¹ = Real.sqrt 2 * (1 / 2 : ℝ) by field_simp; rw [Real.sq_sqrt (by norm_num)]]; ring
    have hw0IM : w0I.Mem E.w0C.im := by
      convert ivSub_mem (ivNeg_mem (ivMul_mem hrVM hyI))
        (ivMul_mem htKM (ivAdd_mem (ivMul_mem hyI (ivSub_mem hs (ivMul_mem rIv_mem hrM))) (ivMul_mem hyR (ivNeg_mem (ivMul_mem rIv_mem hiM))))) using 1
      unfold EscapeData.w0C EscapeData.RVal; rw [hdiv_y]
      simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
      rw [show (Real.sqrt 2)⁻¹ = Real.sqrt 2 * (1 / 2 : ℝ) by field_simp; rw [Real.sq_sqrt (by norm_num)]]; ring
    set w0S := ivAdd (ivSq w0R) (ivSq w0I); have hw0SM := ivAddSq_mem_norm_sq hw0RM hw0IM
    by_cases hr1 : (rule == 1) = true
    · simp only [hr1, ↓reduceIte] at hchk
      have hposR := div_pos (by exact_mod_cast of_decide_eq_true hchk : (0 : ℝ) < (w0S.lo - q2Iv.hi : Int)) SReal_pos
      rw [Int.cast_sub, sub_div] at hposR
      have hw02 : ‖E.w0C‖ ^ 2 ≤ ((12583 : ℝ) / 25000) ^ 2 := by
        simpa [qVal] using pow_le_pow_left₀ (norm_nonneg _) E.disk2_containment.1 2
      linarith [hw0SM.1, q2Iv_mem.2]
    · simp only [hr1, Bool.false_eq_true, ↓reduceIte] at hchk
      exact E.checkLeafStage2_disks hi0 hvP hgP ht hs hv hiK hth hz hh hyI hyR
        hvM hmN hg hgM hrM hiM hrVM htKM hw0RM hw0IM hw0SM hpM hscVM hq0H hremVH hK hK0 hchk

lemma checkLeaf_sound {tIv : Iv} {iHi vLo vHi : Int} {b : Box7}
    {rule m2Mode er ei mr mi : Int} {x0 x1 x2 x3 x4 x5 x6 uReR : ℝ}
    (ht0 : 0 ≤ tIv.lo) (ht : tIv.Mem E.t) (hi0 : 0 ≤ iHi) (hb : b.Mem x0 x1 x2 x3 x4 x5 x6)
    (hx0 : E.v = (vLo : ℝ) / SReal + x0 * ((vHi - vLo : Int) : ℝ) / SReal)
    (hx1 : 1 / (E.k : ℝ) = x1 * ((iHi : ℝ) / SReal))
    (hx2 : E.th = x2) (hx3 : E.zParam = x3) (hx4 : uReR = 2 * x4 - 1) (huB : -1 ≤ uReR ∧ uReR ≤ 1)
    (hmuR : E.muC.re = (E.s + uReR * Real.sqrt (2 * E.zParam * E.PVal)) / (2 * rVal))
    (hmuI : E.muC.im = Real.sqrt ((E.s - uReR * Real.sqrt (2 * E.zParam * E.PVal)) ^ 2 / 2 + 2 * (1 - uReR ^ 2) * (E.zParam * E.PVal)))
    (hx5 : E.hVal = cVal + x5 * (1 - cVal)) (hx6 : E.yC.im = 2 * (44 / 100 : ℝ) * x6 - 44 / 100)
    (hyRe_eq : E.yC.re = Real.sqrt (1 - E.yC.im ^ 2))
    (hchk : checkLeaf tIv iHi vLo vHi b rule m2Mode er ei mr mi = true) :
    False := by
  unfold checkLeaf at hchk; simp only [forceIv_eq] at hchk
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
  have hd0 := ivDyadic_mem b.i0 b.s0 hb0.1 hb0.2; have hd1 := ivDyadic_mem b.i1 b.s1 hb1.1 hb1.2
  have hd2 := ivDyadic_mem b.i2 b.s2 hb2.1 hb2.2; have hd3 := ivDyadic_mem b.i3 b.s3 hb3.1 hb3.2
  have hd4 := ivDyadic_mem b.i4 b.s4 hb4.1 hb4.2; have hd5 := ivDyadic_mem b.i5 b.s5 hb5.1 hb5.2
  have hd6 := ivDyadic_mem b.i6 b.s6 hb6.1 hb6.2
  set v := ivAdd (ivPt vLo) (ivMul (ivDyadic b.i0 b.s0) (ivPt (vHi - vLo)))
  have hvM : v.Mem E.v := by rw [hx0]; convert ivAdd_mem (ivPt_mem vLo) (ivMul_mem hd0 (ivPt_mem (vHi - vLo))) using 1; ring
  set invK := ivMul (ivDyadic b.i1 b.s1) (ivPt iHi)
  have hiKM : invK.Mem (1 / (E.k : ℝ)) := by rw [hx1]; exact ivMul_mem hd1 (ivPt_mem iHi)
  have hiK0 : 0 ≤ invK.lo := by
    unfold invK ivMul min4 floorDiv
    have hdl : 0 ≤ (ivDyadic b.i1 b.s1).lo := by
      unfold ivDyadic floorDiv; exact Int.ediv_nonneg (mul_nonneg (Int.natCast_nonneg _) (by unfold SC; norm_num)) (Int.natCast_nonneg _)
    have hdh : 0 ≤ (ivDyadic b.i1 b.s1).hi := by
      have ha := le_trans (div_nonneg (by exact_mod_cast hdl) SReal_pos.le) (le_trans hd1.1 hd1.2)
      have hhiR : (0 : ℝ) ≤ ((ivDyadic b.i1 b.s1).hi : ℝ) := by
        have hmul := mul_nonneg ha SReal_pos.le
        rwa [div_mul_cancel₀ _ SReal_pos.ne'] at hmul
      exact_mod_cast hhiR
    exact Int.ediv_nonneg (le_min (le_min (mul_nonneg hdl hi0) (mul_nonneg hdl hi0))
      (le_min (mul_nonneg hdh hi0) (mul_nonneg hdh hi0))) (by unfold SC; norm_num)
  set th := ivDyadic b.i2 b.s2; have hthM : th.Mem E.th := by rw [hx2]; exact hd2
  set zIv := ivDyadic b.i3 b.s3; have hzM : zIv.Mem E.zParam := by rw [hx3]; exact hd3
  set uRe := ivSub (ivMul twoIv (ivDyadic b.i4 b.s4)) oneIv; have huRM : uRe.Mem uReR := by rw [hx4]; exact ivSub_mem (ivMul_mem twoIv_mem hd4) oneIv_mem
  set hIv := ivAdd cIv (ivMul (ivDyadic b.i5 b.s5) oneMinusCIv); have hhM : hIv.Mem E.hVal := by rw [hx5]; exact ivAdd_mem cIv_mem (ivMul_mem hd5 oneMinusCIv_mem)
  set yIm := ivSub (ivMul twoYimMaxIv (ivDyadic b.i6 b.s6)) yimMaxIv; have hyIM : yIm.Mem E.yC.im := by rw [hx6]; exact ivSub_mem (ivMul_mem twoYimMaxIv_mem hd6) yimMaxIv_mem
  set yRe := ivSqrtNN (ivSub oneIv (ivSq yIm))
  have hyRM : yRe.Mem E.yC.re := by
    rw [hyRe_eq]
    have h1y : 0 ≤ 1 - E.yC.im ^ 2 := by have h1 := E.norm_yC; have h2 := complex_norm_sq E.yC; rw [h1, one_pow] at h2; nlinarith [sq_nonneg E.yC.re]
    have hsub := ivSub_mem oneIv_mem (ivSq_mem hyIM); rw [← sq] at hsub; exact ivSqrtNN_mem_of_nonneg hsub h1y
  set s := ivAdd rIv tIv; have hsM : s.Mem E.s := by rw [E.s_eq]; exact ivAdd_mem rIv_mem ht
  set vM := ivSub v (ivMul s invK); have hvMM : vM.Mem E.vm := by rw [E.vm_eq]; convert ivSub_mem hvM (ivMul_mem hsM hiKM) using 1; ring
  set mNorm := ivAdd (ivSub oneIv (ivDivPos v rIv)) (ivDivPos (ivMul th tIv) rIv)
  have hmNM : mNorm.Mem E.mNorm := by
    rw [E.mNorm_eq]
    exact ivAdd_mem (ivSub_mem oneIv_mem (ivDivPos_mem hvM rIv_mem (by unfold rIv rLo; norm_num)))
      (ivDivPos_mem (ivMul_mem hthM ht) rIv_mem (by unfold rIv rLo; norm_num))
  by_cases hrm1 : (rule == -1) = true
  · simp only [hrm1, ↓reduceIte] at hchk
    rcases of_decide_eq_true hchk with hvm0 | hm0
    · have hmul := mul_le_mul_of_nonneg_right hvMM.2 SReal_pos.le
      rw [div_mul_cancel₀ _ SReal_pos.ne'] at hmul
      linarith [mul_pos E.vm_pos SReal_pos, (by exact_mod_cast hvm0 : (vM.hi : ℝ) ≤ 0)]
    · have hmul := mul_le_mul_of_nonneg_right hmNM.2 SReal_pos.le
      rw [div_mul_cancel₀ _ SReal_pos.ne'] at hmul
      linarith [mul_pos E.mNorm_pos SReal_pos, (by exact_mod_cast hm0 : (mNorm.hi : ℝ) ≤ 0)]
  · simp only [hrm1, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases guard_pos_lo hchk with ⟨hp1, hchk⟩
    set gam := ivDivPos mNorm v; set gamM := ivDivPos mNorm vM
    have hgM : gam.Mem E.gam := ivDivPos_mem hmNM hvM hp1.2.2
    have hgMM : gamM.Mem E.gamM := ivDivPos_mem hmNM hvMM hp1.1
    rcases guard_pos_lo hchk with ⟨hp2, hchk⟩
    exact E.checkLeafStage2_sound ht0 hiK0 hp1.2.2 hp2.1 ht hsM hvM hiKM hthM hzM huRM huB
      hmuR hmuI hhM hyIM hyRM hvMM hmNM hgM hgMM hchk

end EscapeData

end C42a
