module

public import TuranPowerSum.LeafStage2AndLeafSound
public import TuranPowerSum.AllSlabs


@[expose] public section

namespace C42a

open scoped BigOperators

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}

private lemma runCover_sound (E : EscapeData hn z) {tIv : Iv} {iHi vLo vHi : Int}
    {x0 x1 x2 x3 x4 x5 x6 uReR : ℝ}
    (ht_lo_nn : 0 ≤ tIv.lo) (ht : tIv.Mem E.t) (hi_nn : 0 ≤ iHi)
    (hx0 : E.v = (vLo : ℝ) / SReal + x0 * ((vHi - vLo : Int) : ℝ) / SReal)
    (hx1 : 1 / (E.k : ℝ) = x1 * ((iHi : ℝ) / SReal))
    (hx2 : E.th = x2) (hx3 : E.zParam = x3)
    (hx4 : uReR = 2 * x4 - 1) (huRe_bounds : -1 ≤ uReR ∧ uReR ≤ 1)
    (hreMu_eq : E.muC.re = (E.s + uReR * Real.sqrt (2 * E.zParam * E.PVal)) / (2 * rVal))
    (himMu_eq : E.muC.im = Real.sqrt
      ((E.s - uReR * Real.sqrt (2 * E.zParam * E.PVal)) ^ 2 / 2 +
        2 * (1 - uReR ^ 2) * (E.zParam * E.PVal)))
    (hx5 : E.hVal = cVal + x5 * (1 - cVal))
    (hx6 : E.yC.im = 2 * (44 / 100 : ℝ) * x6 - 44 / 100)
    (hyRe_eq : E.yC.re = Real.sqrt (1 - E.yC.im ^ 2)) :
    ∀ (cells : List CellCert) (stk stk' : List Box7),
      (∀ b ∈ stk, ¬ b.Mem x0 x1 x2 x3 x4 x5 x6) →
      runCover tIv iHi vLo vHi stk cells = some stk' →
      ∀ b ∈ stk', ¬ b.Mem x0 x1 x2 x3 x4 x5 x6
  | [], stk, stk', hinv, h => by simp only [runCover, Option.some.injEq] at h; rwa [← h]
  | c :: rest, stk, stk', hinv, h => by
      unfold runCover at h
      by_cases hleaf : checkLeaf tIv iHi vLo vHi c.box c.rule c.m2Mode c.er c.ei c.mr c.mi = true
      · rw [hleaf] at h; simp only [↓reduceIte] at h
        have hc : ¬ c.box.Mem x0 x1 x2 x3 x4 x5 x6 := fun hmem =>
          E.checkLeaf_sound ht_lo_nn ht hi_nn hmem hx0 hx1 hx2 hx3 hx4 huRe_bounds
            hreMu_eq himMu_eq hx5 hx6 hyRe_eq hleaf
        have hinv1 : ∀ b ∈ c.box :: stk, ¬ b.Mem x0 x1 x2 x3 x4 x5 x6 := fun b hb => by
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact hc
          · exact hinv b hb'
        cases hm : applyMerges (c.box :: stk) c.merges with
        | none => rw [hm] at h; simp at h
        | some stk1 =>
            rw [hm] at h
            exact runCover_sound E ht_lo_nn ht hi_nn hx0 hx1 hx2 hx3 hx4 huRe_bounds
              hreMu_eq himMu_eq hx5 hx6 hyRe_eq rest stk1 stk'
              (applyMerges_sound c.merges (c.box :: stk) stk1 hinv1 hm) h
      · have hf := Bool.eq_false_iff.mpr hleaf; rw [hf] at h; simp at h

private lemma checkCover_sound (E : EscapeData hn z) {tIv : Iv} {iHi vLo vHi : Int}
    {x0 x1 x2 x3 x4 x5 x6 uReR : ℝ}
    (ht_lo_nn : 0 ≤ tIv.lo) (ht : tIv.Mem E.t) (hi_nn : 0 ≤ iHi)
    (hx0 : E.v = (vLo : ℝ) / SReal + x0 * ((vHi - vLo : Int) : ℝ) / SReal)
    (hx1 : 1 / (E.k : ℝ) = x1 * ((iHi : ℝ) / SReal))
    (hx2 : E.th = x2) (hx3 : E.zParam = x3)
    (hx4 : uReR = 2 * x4 - 1) (huRe_bounds : -1 ≤ uReR ∧ uReR ≤ 1)
    (hreMu_eq : E.muC.re = (E.s + uReR * Real.sqrt (2 * E.zParam * E.PVal)) / (2 * rVal))
    (himMu_eq : E.muC.im = Real.sqrt
      ((E.s - uReR * Real.sqrt (2 * E.zParam * E.PVal)) ^ 2 / 2 +
        2 * (1 - uReR ^ 2) * (E.zParam * E.PVal)))
    (hx5 : E.hVal = cVal + x5 * (1 - cVal))
    (hx6 : E.yC.im = 2 * (44 / 100 : ℝ) * x6 - 44 / 100)
    (hyRe_eq : E.yC.re = Real.sqrt (1 - E.yC.im ^ 2))
    (cells : List CellCert) (hunit : unitBox7.Mem x0 x1 x2 x3 x4 x5 x6)
    (hchk : checkCover tIv iHi vLo vHi cells = true) : False := by
  unfold checkCover at hchk
  cases hrun : runCover tIv iHi vLo vHi [] cells with
  | none => rw [hrun] at hchk; exact Bool.noConfusion hchk
  | some stk =>
      cases stk with
      | nil => rw [hrun] at hchk; exact Bool.noConfusion hchk
      | cons b rest =>
          cases rest with
          | cons _ _ => rw [hrun] at hchk; exact Bool.noConfusion hchk
          | nil =>
              rw [hrun] at hchk
              have hbeq : b = unitBox7 := beq_iff_eq.mp hchk
              have hinv := runCover_sound E ht_lo_nn ht hi_nn hx0 hx1 hx2 hx3 hx4 huRe_bounds
                hreMu_eq himMu_eq hx5 hx6 hyRe_eq cells [] [b] (by simp) hrun
              exact hinv b (by simp) (hbeq ▸ hunit)

theorem checkSlab_sound (E : EscapeData hn z) (him_nn : 0 ≤ E.muC.im) {sl : SlabCert}
    (hchk : checkSlab sl = true)
    (ht_lo : (sl.tLoNum : ℝ) / 1000000 ≤ E.t)
    (ht_hi : E.t ≤ (sl.tHiNum : ℝ) / 1000000) :
    False := by
  unfold checkSlab slabPreOk at hchk
  simp only [forceIv_eq, Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨hbounds, hIHi⟩, hVB⟩, hOA⟩, hTr⟩ := hchk
  obtain ⟨htLo_nn, _⟩ := of_decide_eq_true hbounds
  have hinv_rat := inv_k_le_rational hn z E.hk2 E.hXpos E.hdel E.heta_nn E.heta_sum E.hRad
  have hi_le : 1 / (E.k : ℝ) ≤ (sl.iHi : ℝ) / SReal :=
    inv_k_le_iHi_of_checkIHi hIHi E.t_pos ht_hi hinv_rat
  have hi_pos : (0 : ℝ) < (sl.iHi : ℝ) / SReal := lt_of_lt_of_le (by positivity [E.kR_pos]) hi_le
  have hi_nn : 0 ≤ sl.iHi := by
    have : (0 : ℝ) ≤ (sl.iHi : ℝ) := by
      have := mul_nonneg hi_pos.le SReal_pos.le; rwa [div_mul_cancel₀ _ SReal_pos.ne'] at this
    exact_mod_cast this
  obtain ⟨hvLo_pos, hv_lo, hv_hi⟩ := E.checkVBounds_sound hVB ht_hi hi_le
  obtain ⟨_, _, hyRe_eq⟩ :=
    E.inner_arc_of_checkOuterArc hOA ht_lo ht_hi hi_le hvLo_pos hv_lo hv_hi
  obtain ⟨uReR, huRe_lo, huRe_hi, hreMu_eq, himMu_eq⟩ := E.mu_sos_param him_nn
  set x0 : ℝ := if sl.vHi = sl.vLo then 0 else (E.v - (sl.vLo : ℝ) / SReal) / (((sl.vHi - sl.vLo : Int) : ℝ) / SReal)
  have hx0_mem : 0 ≤ x0 ∧ x0 ≤ 1 := by
    dsimp only [x0]; split_ifs with heq
    · norm_num
    · have hlt : sl.vLo < sl.vHi := by
        have hleR := le_trans hv_lo hv_hi
        have hle : sl.vLo ≤ sl.vHi := by
          have : (sl.vLo : ℝ) ≤ (sl.vHi : ℝ) := by
            have := mul_le_mul_of_nonneg_right hleR SReal_pos.le
            rwa [div_mul_cancel₀ _ SReal_pos.ne', div_mul_cancel₀ _ SReal_pos.ne'] at this
          exact_mod_cast this
        omega
      have hden : 0 < ((sl.vHi - sl.vLo : Int) : ℝ) / SReal :=
        div_pos (by exact_mod_cast Int.sub_pos.2 hlt) SReal_pos
      refine ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).2 ?_⟩
      rw [Int.cast_sub, sub_div]; linarith
  have hx0_eq : E.v = (sl.vLo : ℝ) / SReal + x0 * ((sl.vHi - sl.vLo : Int) : ℝ) / SReal := by
    dsimp only [x0]; split_ifs with heq
    · rw [heq] at hv_hi ⊢; simp only [sub_self, Int.cast_zero, mul_zero, zero_div, add_zero]; linarith
    · have hne : ((sl.vHi - sl.vLo : Int) : ℝ) / SReal ≠ 0 := by
        intro h0
        have h1 : ((sl.vHi - sl.vLo : Int) : ℝ) = 0 := by
          have := congrArg (· * SReal) h0; rwa [div_mul_cancel₀ _ SReal_pos.ne', zero_mul] at this
        have h2 : sl.vHi - sl.vLo = 0 := by exact_mod_cast h1
        omega
      calc E.v = (sl.vLo : ℝ) / SReal + (E.v - (sl.vLo : ℝ) / SReal) := by ring
        _ = (sl.vLo : ℝ) / SReal + (E.v - (sl.vLo : ℝ) / SReal) / (((sl.vHi - sl.vLo : Int) : ℝ) / SReal) *
              (((sl.vHi - sl.vLo : Int) : ℝ) / SReal) := by rw [div_mul_cancel₀ _ hne]
        _ = _ := by ring
  set x1 : ℝ := (1 / (E.k : ℝ)) / ((sl.iHi : ℝ) / SReal)
  have hx1_mem : 0 ≤ x1 ∧ x1 ≤ 1 := ⟨div_nonneg (by positivity [E.kR_pos]) hi_pos.le, (div_le_one hi_pos).2 hi_le⟩
  have hx1_eq : 1 / (E.k : ℝ) = x1 * ((sl.iHi : ℝ) / SReal) := (div_mul_cancel₀ _ hi_pos.ne').symm
  set x4 : ℝ := (uReR + 1) / 2
  have hx4_mem : 0 ≤ x4 ∧ x4 ≤ 1 := ⟨by dsimp only [x4]; linarith, by dsimp only [x4]; linarith⟩
  have hx4_eq : uReR = 2 * x4 - 1 := by dsimp only [x4]; ring
  set x5 : ℝ := (E.hVal - cVal) / (1 - cVal)
  have h1mc_pos : 0 < 1 - cVal := by unfold cVal; norm_num
  have hx5_mem : 0 ≤ x5 ∧ x5 ≤ 1 :=
    ⟨div_nonneg (by linarith [E.hVal_bounds.1]) h1mc_pos.le, (div_le_one h1mc_pos).2 (by linarith [E.hVal_bounds.2.1])⟩
  have hx5_eq : E.hVal = cVal + x5 * (1 - cVal) := by dsimp only [x5]; rw [div_mul_cancel₀ _ h1mc_pos.ne']; ring
  set x6 : ℝ := (E.yC.im + 44 / 100) / (2 * (44 / 100 : ℝ))
  have hx6_mem : 0 ≤ x6 ∧ x6 ≤ 1 := ⟨div_nonneg (by linarith) (by norm_num), (div_le_one (by norm_num)).2 (by linarith)⟩
  have hx6_eq : E.yC.im = 2 * (44 / 100 : ℝ) * x6 - 44 / 100 := by dsimp only [x6]; field_simp; ring
  have ht_lo_nn : 0 ≤ (slabTIv sl).lo := by
    unfold slabTIv floorDiv
    exact Int.ediv_nonneg (mul_nonneg htLo_nn (by unfold SC; norm_num)) (by norm_num)
  exact checkCover_sound E ht_lo_nn (E.tIv_mem_of_num ht_lo ht_hi) hi_nn hx0_eq hx1_eq rfl rfl hx4_eq
    ⟨huRe_lo, huRe_hi⟩ hreMu_eq himMu_eq hx5_eq hx6_eq hyRe_eq sl.cells
    (unitBox7_mem hx0_mem hx1_mem E.th_mem ⟨E.zParam_mem.1.le, E.zParam_mem.2⟩ hx4_mem hx5_mem hx6_mem)
    hTr

theorem checkContiguous_sound (E : EscapeData hn z) (him_nn : 0 ≤ E.muC.im) :
    ∀ (slabs : List SlabCert) (cur target : Int),
      checkContiguous cur slabs target = true →
      (cur : ℝ) / 1000000 ≤ E.t → E.t < (target : ℝ) / 1000000 → False
  | [], cur, target, hchk, hlo, hhi => by
    simp only [checkContiguous] at hchk
    have hleR : (target : ℝ) / 1000000 ≤ (cur : ℝ) / 1000000 :=
      div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hchk) (by norm_num)
    linarith
  | sl :: rest, cur, target, hchk, hlo, hhi => by
    simp only [checkContiguous, Bool.and_eq_true] at hchk
    obtain ⟨⟨heq, hsl⟩, hrest⟩ := hchk
    have hcur : sl.tLoNum = cur := of_decide_eq_true heq
    by_cases hle : E.t ≤ (sl.tHiNum : ℝ) / 1000000
    · exact E.checkSlab_sound him_nn hsl (by rw [hcur]; exact hlo) hle
    · exact checkContiguous_sound E him_nn rest sl.tHiNum target hrest (le_of_not_ge hle) hhi

end EscapeData

private lemma t_upper_bound_4697 : (qVal - 1 / 2) / rVal < (4697 : ℝ) / 1000000 := by
  have h1 : ((qVal - 1 / 2) / rVal) ^ 2 < ((4697 : ℝ) / 1000000) ^ 2 := by
    rw [div_pow, rVal_sq]; unfold qVal; norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1

private lemma aSeq_star {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    aSeq hn (fun i => star (z i)) j = aSeq hn z j := by unfold aSeq; rw [bSeq_star, norm_star]

private lemma XSeq_star {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    XSeq hn (fun i => star (z i)) j = XSeq hn z j := by unfold XSeq; rw [CSeq_star, norm_star]

private lemma ASeq_star {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    ASeq hn (fun i => star (z i)) j = ASeq hn z j := by unfold ASeq aSeq; simp_rw [bSeq_star, norm_star]

private lemma deltaSeq_star {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (m : ℕ) :
    deltaSeq hn (fun i => star (z i)) m = deltaSeq hn z m := by
  unfold deltaSeq XSeq ASeq aSeq; simp_rw [CSeq_star, bSeq_star, norm_star]

private lemma etaSeq_star {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    etaSeq hn (fun i => star (z i)) j = etaSeq hn z j := by
  unfold etaSeq XSeq aSeq; rw [bSeq_star, CSeq_star, star_star, norm_star, norm_star]
  rw [show (star (bSeq hn z j) * CSeq hn z (j - 1)).re = (bSeq hn z j * star (CSeq hn z (j - 1))).re by
    simp [Complex.mul_re]]

private lemma bSeq_mul_star_CSeq_re {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) (j : ℕ) :
    (bSeq hn (fun i => star (z i)) j * star (CSeq hn (fun i => star (z i)) (j - 1))).re =
      (bSeq hn z j * star (CSeq hn z (j - 1))).re := by
  rw [bSeq_star, CSeq_star, star_star, Complex.star_def]; simp [Complex.mul_re]

private noncomputable def EscapeData.conj {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}
    (E : EscapeData hn z) : EscapeData hn (fun i => star (z i)) where
  hz0 := by simp [E.hz0]
  hS := fun l hl => by rw [powerSum_star, norm_star]; exact E.hS l hl
  k := E.k
  hk2 := E.hk2
  hk_le := E.hk_le
  hmin := fun i hi1 hik => by
    rw [aSeq_star, XSeq_star, bSeq_mul_star_CSeq_re]; exact E.hmin i hi1 hik
  hre_pos := by rw [bSeq_mul_star_CSeq_re]; exact E.hre_pos
  hkesc := by rw [aSeq_star, XSeq_star, bSeq_mul_star_CSeq_re]; exact E.hkesc
  hak_pos := by rw [aSeq_star]; exact E.hak_pos
  hXpos := fun j hjk => by rw [XSeq_star]; exact E.hXpos j hjk
  hXmono := fun j hj1 hjk => by rw [XSeq_star, XSeq_star]; exact E.hXmono j hj1 hjk
  hdel := fun j hjk => by rw [deltaSeq_star, deltaSeq_star]; exact E.hdel j hjk
  heta_nn := fun j hj1 hjk => by rw [etaSeq_star]; exact E.heta_nn j hj1 hjk
  heta_sum := by simp_rw [etaSeq_star, deltaSeq_star]; exact E.heta_sum
  ht_bounds := by rw [XSeq_star, ASeq_star]; exact E.ht_bounds
  hR1 := fun j hj1 hjk => by
    rw [aSeq_star, XSeq_star, deltaSeq_star, etaSeq_star]; exact E.hR1 j hj1 hjk
  hRad := fun j hj1 hjk => by
    rw [aSeq_star, XSeq_star, ASeq_star, etaSeq_star]; exact E.hRad j hj1 hjk

private lemma EscapeData.conj_muC {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z) :
    E.conj.muC = star E.muC := by
  have hA : E.conj.A = E.A := by unfold EscapeData.A EscapeData.conj; exact ASeq_star hn z _
  have hX : E.conj.X = E.X := by unfold EscapeData.X EscapeData.conj; exact XSeq_star hn z _
  have hd : E.conj.dC = star E.dC := by
    unfold EscapeData.dC
    change (CSeq hn (fun i => star (z i)) (E.k - 1) - (E.k : ℂ) * bSeq hn (fun i => star (z i)) E.k) / (E.conj.A : ℂ) = _
    rw [CSeq_star, bSeq_star, hA, star_div₀, star_sub, star_mul, Complex.star_def,
      Complex.conj_natCast, Complex.conj_ofReal]
    ring
  have hx : E.conj.xC = star E.xC := by
    unfold EscapeData.xC
    change CSeq hn (fun i => star (z i)) (E.k - 1) / (E.conj.X : ℂ) = _
    rw [CSeq_star, hX, star_div₀, Complex.star_def, Complex.conj_ofReal]
  unfold EscapeData.muC
  rw [hd, hx, star_star, star_div₀, star_mul, star_star, Complex.star_def, Complex.conj_ofReal]
  change (starRingEnd ℂ) E.dC * E.xC / (rVal : ℂ) = E.xC * (starRingEnd ℂ) E.dC / (rVal : ℂ)
  ring

private lemma no_small_normalized_tuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hz0 : z ⟨0, hn⟩ = 1) (hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal) :
    False := by
  obtain ⟨k, hk2, hk_le, hmin, hre_pos, hkesc, hak_pos, hXpos, hXmono, hdel, heta_nn, heta_sum,
    ht_bounds, hR1, hRad⟩ := exists_escape_index hn z hz0 hS
  let E : EscapeData hn z :=
    ⟨hz0, hS, k, hk2, hk_le, hmin, hre_pos, hkesc, hak_pos, hXpos, hXmono, hdel, heta_nn,
      heta_sum, ht_bounds, hR1, hRad⟩
  have hcontra_of_im : ∀ {w : Fin n → ℂ} (Ew : EscapeData hn w), 0 ≤ Ew.muC.im → False := fun Ew him =>
    Ew.checkContiguous_sound him allSlabs 0 4697 allSlabs_contiguous
      (by simp [Ew.t_pos.le]) (by push_cast; exact lt_trans Ew.t_lt t_upper_bound_4697)
  by_cases him : 0 ≤ E.muC.im
  · exact hcontra_of_im E him
  · exact hcontra_of_im E.conj (by rw [E.conj_muC, Complex.star_def, Complex.conj_im]; linarith)

theorem maxPowerSum_gt_qVal {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hmax : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z i‖) = 1) :
    (12583 : ℝ) / 25000 < maxPowerSum hn z := by
  by_contra hle; push Not at hle
  obtain ⟨z', hz0', _, hnorm_eq⟩ := exists_normalized_tuple hn z hmax
  exact no_small_normalized_tuple hn z' hz0' fun l hl => by
    rw [hnorm_eq l]; exact le_trans (Finset.le_sup' (fun k => ‖powerSum z k‖) hl) hle

private lemma unit_witness_props (n : ℕ) (hn : 1 ≤ n) :
    let z0 : Fin n → ℂ := fun i => if i = ⟨0, hn⟩ then 1 else 0
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z0 i‖) = 1 ∧
      maxPowerSum hn z0 = 1 := by
  intro z0
  have hsup : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z0 i‖) = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun i _ => by dsimp only [z0]; split_ifs <;> simp
    · simpa [z0] using Finset.le_sup' (fun i => ‖z0 i‖) (Finset.mem_univ ⟨0, hn⟩)
  have hps : ∀ k, 1 ≤ k → powerSum z0 k = 1 := fun k hk => by
    unfold powerSum
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [z0]
    · intro i _ hi; simp [z0, hi, zero_pow (by omega : k ≠ 0)]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨hsup, le_antisymm (Finset.sup'_le _ _ fun k hk => by rw [hps k (Finset.mem_Icc.1 hk).1, norm_one]) ?_⟩
  unfold maxPowerSum
  simpa [hps 1 le_rfl] using Finset.le_sup' (fun k => ‖powerSum z0 k‖) (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)

theorem turanR_ge_12583_25000 (n : ℕ) (hn : 1 ≤ n) : (12583 : ℝ) / 25000 ≤ turanR n hn := by
  unfold turanR; apply le_csInf
  · obtain ⟨hsup, _⟩ := unit_witness_props n hn; exact ⟨_, _, hsup, rfl⟩
  · rintro M ⟨z, hmax, rfl⟩; exact (maxPowerSum_gt_qVal hn z hmax).le

theorem turanR_le_one (n : ℕ) (hn : 1 ≤ n) : turanR n hn ≤ 1 := by
  unfold turanR; obtain ⟨hsup, hmax⟩ := unit_witness_props n hn
  refine csInf_le ⟨(12583 : ℝ) / 25000, ?_⟩ ⟨_, hsup, hmax.symm⟩
  rintro M ⟨z, hz, rfl⟩; exact (maxPowerSum_gt_qVal hn z hz).le

theorem turanC42_ge_12583_25000 : (12583 : ℝ) / 25000 ≤ turanC42 := by
  unfold turanC42; apply Filter.le_limsup_of_frequently_le
  · refine (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩).frequently
    simp only [hn, ↓reduceDIte]; exact turanR_ge_12583_25000 n hn
  · refine ⟨1, Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩⟩
    simp only [hn, ↓reduceDIte]; exact turanR_le_one n hn

end C42a
