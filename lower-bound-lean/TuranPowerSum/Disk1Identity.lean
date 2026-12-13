module

public import TuranPowerSum.OuterArcAndRules


@[expose] public section

namespace C42a

open scoped BigOperators

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ}

noncomputable def vjDir (_E : EscapeData hn z) (j : ℕ) : ℂ :=
  if bSeq hn z j = 0 then 1 else bSeq hn z j / (aSeq hn z j : ℂ)

lemma vjDir_norm (E : EscapeData hn z) (j : ℕ) : ‖E.vjDir j‖ = 1 := by
  unfold vjDir; split_ifs with h0
  · exact norm_one
  · have ha : 0 < aSeq hn z j := norm_pos_iff.2 h0
    dsimp only [aSeq] at ha ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_self ha.ne']

lemma vjDir_mul (E : EscapeData hn z) (j : ℕ) : (aSeq hn z j : ℂ) * E.vjDir j = bSeq hn z j := by
  unfold vjDir; split_ifs with h0
  · simp [aSeq, h0]
  · have ha : (aSeq hn z j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 h0).ne'
    field_simp [ha]

lemma vjDir_unit (E : EscapeData hn z) (j : ℕ) : star (E.vjDir j) * E.vjDir j = 1 :=
  complex_unit_star_mul (E.vjDir_norm j)

variable (E : EscapeData hn z)

noncomputable def hBarC : ℂ :=
  ((E.V / E.A : ℝ) : ℂ) * star E.uC * ((E.RVal : ℂ) * star E.yC - (E.hVal : ℂ))

lemma hhBar_sum_eq :
    ∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j)) = (E.A : ℂ) * E.hBarC := by
  have hU_ne : (‖E.UC‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.hVal_bounds.2.2.ne'
  have hA_ne : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
  have hX_ne : (E.X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.X_pos.ne'
  have hsum_jb : ∑ j ∈ Finset.range E.k, (j : ℂ) * bSeq hn z j =
      (E.V : ℂ) * E.uC * ((E.RVal : ℂ) * E.yC - (E.hVal : ℂ)) := by
    have hgen : ∀ m, 1 ≤ m → ∑ j ∈ Finset.range m, (j : ℂ) * bSeq hn z j = (m : ℂ) * CSeq hn z (m - 1) - USeq hn z m := by
      intro m hm1; induction m with
      | zero => omega
      | succ p ih =>
        cases p with
        | zero => simp [USeq, CSeq_zero]
        | succ q =>
          have h1 := ih (by omega); simp only [Nat.add_sub_cancel] at h1 ⊢
          rw [Finset.sum_range_succ, h1]
          have hU : USeq hn z (q + 2) = USeq hn z (q + 1) + CSeq hn z (q + 1) := by unfold USeq; rw [Finset.sum_range_succ]
          rw [hU, CSeq_succ]; push_cast; ring
    rw [hgen E.k (by have := E.hk2; omega)]
    have hCk1 : CSeq hn z (E.k - 1) = (E.X : ℂ) * E.xC := by unfold xC; field_simp [hX_ne]
    have hRV : (E.V : ℂ) * (E.RVal : ℂ) = (E.k : ℂ) * (E.X : ℂ) := by
      exact_mod_cast (by unfold RVal v; rw [E.X_eq_sA]; field_simp [E.A_pos.ne', E.kR_pos.ne', E.V_pos.ne'] : E.V * E.RVal = (E.k : ℝ) * E.X)
    have hhV : (E.V : ℂ) * (E.hVal : ℂ) = (‖E.UC‖ : ℂ) := by
      exact_mod_cast (by unfold hVal; exact mul_div_cancel₀ _ E.V_pos.ne' : E.V * E.hVal = ‖E.UC‖)
    have huy : E.uC * E.yC = E.xC := by
      unfold yC; calc E.uC * (E.xC * star E.uC) = E.xC * (E.uC * star E.uC) := by ring
        _ = E.xC := by rw [complex_unit_mul_star E.norm_uC, mul_one]
    have hUeq : (‖E.UC‖ : ℂ) * E.uC = E.UC := by unfold uC; field_simp [hU_ne]
    change (E.k : ℂ) * CSeq hn z (E.k - 1) - E.UC = _; rw [hCk1, ← hUeq]
    calc (E.k : ℂ) * ((E.X : ℂ) * E.xC) - (‖E.UC‖ : ℂ) * E.uC
        = ((E.V : ℂ) * (E.RVal : ℂ)) * (E.uC * E.yC) - ((E.V : ℂ) * (E.hVal : ℂ)) * E.uC := by rw [hRV, huy, hhV]; ring
      _ = _ := by ring
  have h1 : ∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j)) =
      star (∑ j ∈ Finset.range E.k, (j : ℂ) * bSeq hn z j) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← E.vjDir_mul j, Complex.star_def, map_mul, map_mul, Complex.conj_natCast, Complex.conj_ofReal]; ring
  rw [h1, hsum_jb, Complex.star_def, map_mul, map_mul, map_sub, map_mul]; simp only [Complex.conj_ofReal]
  dsimp only [hBarC]; push_cast
  have hVA : (E.A : ℂ) * ((E.V : ℂ) / (E.A : ℂ)) = (E.V : ℂ) := mul_div_cancel₀ _ hA_ne
  calc (E.V : ℂ) * (starRingEnd ℂ) E.uC * ((E.RVal : ℂ) * (starRingEnd ℂ) E.yC - (E.hVal : ℂ))
      = ((E.A : ℂ) * ((E.V : ℂ) / (E.A : ℂ))) * (starRingEnd ℂ) E.uC *
          ((E.RVal : ℂ) * (starRingEnd ℂ) E.yC - (E.hVal : ℂ)) := by rw [hVA]
    _ = _ := by
        change _ = (E.A : ℂ) * ((E.V : ℂ) / (E.A : ℂ) * (starRingEnd ℂ) E.uC *
          ((E.RVal : ℂ) * (starRingEnd ℂ) E.yC - (E.hVal : ℂ))); ring

lemma hAd_sum_eq :
    ∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) * (E.vjDir j * powerSum z (E.k - j)) = (E.A : ℂ) * E.dC := by
  have hA_ne : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
  have h1 : ∀ j, (aSeq hn z j : ℂ) * (E.vjDir j * powerSum z (E.k - j)) =
      bSeq hn z j * powerSum z (E.k - j) := fun j => by rw [← mul_assoc, E.vjDir_mul j]
  rw [Finset.sum_congr rfl (fun j _ => h1 j), ← biro_N1 hn z E.hz0 E.k (by have := E.hk2; omega)]
  unfold dC; field_simp [hA_ne]

lemma disk1_decomp_and_id :
    let mM : ℂ := (1 / (E.Vm : ℂ)) * ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)
    let T1 : ℂ := ∑ j ∈ Finset.Ico 1 E.k,
      ((E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j : ℝ) : ℂ) * (powerSum z (E.k - j) - mM)
    let T2 : ℂ := ∑ j ∈ Finset.range E.k,
      (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j) - E.hBarC) * (E.vjDir j * powerSum z (E.k - j) - E.dC)
    ∃ uBd : ℂ, ‖uBd‖ ≤ qVal ∧
      E.mC = ((E.vm / E.v : ℝ) : ℂ) * mM + ((E.s / ((E.k : ℝ) * E.v) : ℝ) : ℂ) * uBd ∧
      E.Vm * (qVal ^ 2 - ‖mM‖ ^ 2) ≤ E.V * (qVal ^ 2 - ‖E.mC‖ ^ 2) ∧
      ((E.gam * E.V : ℝ) : ℂ) *
        (mM - ((rVal / E.gam : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC)) = T1 + T2 := by
  intro mM T1 T2
  have hV_ne : (E.V : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.V_pos.ne'
  have hVm_ne : (E.Vm : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.Vm_pos.ne'
  have hX_ne : (E.X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.X_pos.ne'
  have hA_ne : (E.A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.A_pos.ne'
  set uBd : ℂ := (1 / (E.X : ℂ)) * ((XSeq hn z 0 : ℂ) * powerSum z E.k +
      ∑ j ∈ Finset.Ico 1 E.k, ((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j))
  have huBd_norm : ‖uBd‖ ≤ qVal := by
    have htel_X : XSeq hn z 0 + ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z j - XSeq hn z (j - 1)) = E.X := by
      have hgen : ∀ m, 1 ≤ m → XSeq hn z 0 + ∑ j ∈ Finset.Ico 1 m, (XSeq hn z j - XSeq hn z (j - 1)) = XSeq hn z (m - 1) := by
        intro m hm1; induction m with
        | zero => omega
        | succ p ih =>
          cases p with
          | zero => simp
          | succ q =>
            have hIco : Finset.Ico 1 (q + 2) = insert (q + 1) (Finset.Ico 1 (q + 1)) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp)]
            have h1 := ih (by omega); simp only [Nat.add_sub_cancel] at h1 ⊢; linarith
      exact hgen E.k (by have := E.hk2; omega)
    dsimp only [uBd]
    rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_of_nonneg E.X_pos.le, one_div]
    have hsum : ‖(XSeq hn z 0 : ℂ) * powerSum z E.k +
        ∑ j ∈ Finset.Ico 1 E.k, ((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)‖ ≤ E.X * qVal := by
      have htri1 := norm_add_le ((XSeq hn z 0 : ℂ) * powerSum z E.k)
        (∑ j ∈ Finset.Ico 1 E.k, ((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j))
      have ht0 : ‖(XSeq hn z 0 : ℂ) * powerSum z E.k‖ ≤ XSeq hn z 0 * qVal := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (XSeq_nonneg hn z 0)]
        exact mul_le_mul_of_nonneg_left (E.hS E.k (Finset.mem_Icc.2 ⟨by have := E.hk2; omega, by have := E.hk_le; omega⟩)) (XSeq_nonneg hn z 0)
      have htsum : ‖∑ j ∈ Finset.Ico 1 E.k, ((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)‖ ≤
          (∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z j - XSeq hn z (j - 1))) * qVal := by
        calc _ ≤ ∑ j ∈ Finset.Ico 1 E.k, ‖((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z j - XSeq hn z (j - 1)) * qVal := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hnn : 0 ≤ XSeq hn z j - XSeq hn z (j - 1) := sub_nonneg.2 (E.hXmono j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
              rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
              exact mul_le_mul_of_nonneg_left (E.hS (E.k - j) (Finset.mem_Icc.2 ⟨by have := (Finset.mem_Ico.1 hj).2; omega, by have := E.hk_le; omega⟩)) hnn
          _ = _ := by rw [← Finset.sum_mul]
      linarith [show (XSeq hn z 0 + ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z j - XSeq hn z (j - 1))) * qVal = E.X * qVal by rw [htel_X]]
    have h1 := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 E.X_pos.le)
    rwa [inv_mul_cancel_left₀ E.X_pos.ne'] at h1
  have hVm_ratio : E.vm / E.v = E.Vm / E.V := by unfold vm v; field_simp [E.A_pos.ne', E.kR_pos.ne', E.V_pos.ne']
  have hX_ratio : E.s / ((E.k : ℝ) * E.v) = E.X / E.V := by unfold v; rw [E.X_eq_sA]; field_simp [E.A_pos.ne', E.kR_pos.ne', E.V_pos.ne']
  have hm_decomp : E.mC = ((E.vm / E.v : ℝ) : ℂ) * mM + ((E.s / ((E.k : ℝ) * E.v) : ℝ) : ℂ) * uBd := by
    rw [hVm_ratio, hX_ratio]
    have hsum_eq : ∑ j ∈ Finset.range E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j) = (E.Vm : ℂ) * mM + (E.X : ℂ) * uBd := by
      dsimp only [mM, uBd]
      rw [← mul_assoc, mul_one_div_cancel hVm_ne, one_mul, ← mul_assoc, mul_one_div_cancel hX_ne, one_mul]
      have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
      have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
        ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]; have := E.hk2; omega
      rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton, Nat.sub_zero]
      have hadd : ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z j : ℂ) * powerSum z (E.k - j) =
          (∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)) +
          (∑ j ∈ Finset.Ico 1 E.k, ((XSeq hn z j - XSeq hn z (j - 1) : ℝ) : ℂ) * powerSum z (E.k - j)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [hadd]; ring
    unfold mC; rw [hsum_eq]; push_cast; field_simp [hV_ne]
  have hconv : E.Vm * (qVal ^ 2 - ‖mM‖ ^ 2) ≤ E.V * (qVal ^ 2 - ‖E.mC‖ ^ 2) := by
    set lam := E.Vm / E.V
    have hlam0 : 0 ≤ lam := div_nonneg E.Vm_pos.le E.V_pos.le
    have hlam1 : lam ≤ 1 := by dsimp only [lam]; rw [div_le_one E.V_pos]; linarith [E.Vm_eq, E.X_pos]
    have h1mlam : 1 - lam = E.X / E.V := by dsimp only [lam]; rw [E.Vm_eq]; field_simp [E.V_pos.ne']; ring
    have hm_lam : E.mC = (lam : ℂ) * mM + ((1 - lam : ℝ) : ℂ) * uBd := by rwa [hVm_ratio, hX_ratio, ← h1mlam] at hm_decomp
    have hcsq := complex_convex_norm_sq lam mM uBd hlam0 hlam1; rw [← hm_lam] at hcsq
    have hu2 : ‖uBd‖ ^ 2 ≤ qVal ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huBd_norm 2
    have hle : ‖E.mC‖ ^ 2 ≤ lam * ‖mM‖ ^ 2 + (1 - lam) * qVal ^ 2 := by nlinarith [show 0 ≤ 1 - lam by linarith]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : lam * (qVal ^ 2 - ‖mM‖ ^ 2) ≤ qVal ^ 2 - ‖E.mC‖ ^ 2) E.V_pos.le
    have hVl : E.V * lam = E.Vm := by dsimp only [lam]; exact mul_div_cancel₀ _ E.V_pos.ne'
    nlinarith
  have hAhd : (E.A : ℂ) * E.hBarC * E.dC = (rVal : ℂ) * (E.V : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC) := by
    have hd_eq : E.dC = (rVal : ℂ) * E.muC * E.xC := by
      unfold muC; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 rVal_pos.ne'), mul_assoc, complex_unit_star_mul E.norm_xC, mul_one]
    have hxu : star E.uC * E.xC = E.yC := by unfold yC; ring
    have hVA : (E.A : ℂ) * ((E.V / E.A : ℝ) : ℂ) = (E.V : ℂ) := by push_cast; exact mul_div_cancel₀ _ hA_ne
    dsimp only [hBarC]; rw [hd_eq]
    calc (E.A : ℂ) * (((E.V / E.A : ℝ) : ℂ) * star E.uC * ((E.RVal : ℂ) * star E.yC - (E.hVal : ℂ))) * ((rVal : ℂ) * E.muC * E.xC)
        = (rVal : ℂ) * ((E.A : ℂ) * ((E.V / E.A : ℝ) : ℂ)) * E.muC *
            ((E.RVal : ℂ) * ((star E.uC * E.xC) * star E.yC) - (E.hVal : ℂ) * (star E.uC * E.xC)) := by ring
      _ = _ := by rw [hVA, hxu, complex_unit_mul_star E.norm_yC, mul_one]
  have hmain_id : (E.gamM : ℂ) * (E.Vm : ℂ) * mM - (rVal : ℂ) * (E.V : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC) = T1 + T2 := by
    have hA_sum : ∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) = (E.A : ℂ) := by
      unfold A ASeq
      have hk : E.k - 1 + 1 = E.k := by have := E.hk2; omega
      rw [hk, Complex.ofReal_sum]
    have hT1_exp : T1 = (E.gamM : ℂ) * (E.Vm : ℂ) * mM -
        ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j : ℂ) * powerSum z (E.k - j) := by
      have hzero : ∑ j ∈ Finset.Ico 1 E.k, ((E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← E.M_eq_Ico]
        have h1 : E.gamM * E.Vm = E.M := by unfold gamM mNorm vm; field_simp [E.A_pos.ne', E.kR_pos.ne', E.Vm_pos.ne']
        change ((E.gamM * E.Vm - E.M : ℝ) : ℂ) = 0; rw [h1, sub_self, Complex.ofReal_zero]
      dsimp only [T1]
      have h1 : ∑ j ∈ Finset.Ico 1 E.k, ((E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j : ℝ) : ℂ) * (powerSum z (E.k - j) - mM) =
          (E.gamM : ℂ) * (∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j)) -
            (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j : ℂ) * powerSum z (E.k - j)) -
            (∑ j ∈ Finset.Ico 1 E.k, ((E.gamM * XSeq hn z (j - 1) - (j : ℝ) * aSeq hn z j : ℝ) : ℂ)) * mM := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by push_cast; ring
      rw [h1, hzero, zero_mul, sub_zero]
      have hmM_sum : ∑ j ∈ Finset.Ico 1 E.k, (XSeq hn z (j - 1) : ℂ) * powerSum z (E.k - j) = (E.Vm : ℂ) * mM := by
        dsimp only [mM]; rw [← mul_assoc, mul_one_div_cancel hVm_ne, one_mul]
      rw [hmM_sum]; ring
    have hT2_exp : T2 = (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j : ℂ) * powerSum z (E.k - j)) - (E.A : ℂ) * E.hBarC * E.dC := by
      have hfirst : ∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j)) * (E.vjDir j * powerSum z (E.k - j)) =
          ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j : ℂ) * powerSum z (E.k - j) := by
        have h1 : ∀ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j)) * (E.vjDir j * powerSum z (E.k - j)) =
            ((j : ℝ) * aSeq hn z j : ℂ) * powerSum z (E.k - j) := fun j _ => by
          calc _ = (j : ℂ) * (aSeq hn z j : ℂ) * (star (E.vjDir j) * E.vjDir j) * powerSum z (E.k - j) := by ring
            _ = _ := by rw [E.vjDir_unit j, mul_one]; push_cast; rfl
        rw [Finset.sum_congr rfl h1]
        have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
        have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
          ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]; have := E.hk2; omega
        rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; simp
      dsimp only [T2]
      have hexp : ∑ j ∈ Finset.range E.k,
          (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j) - E.hBarC) * (E.vjDir j * powerSum z (E.k - j) - E.dC) =
          (∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j)) * (E.vjDir j * powerSum z (E.k - j))) -
            (∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) * ((j : ℂ) * star (E.vjDir j))) * E.dC -
            E.hBarC * (∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ) * (E.vjDir j * powerSum z (E.k - j))) +
            (∑ j ∈ Finset.range E.k, (aSeq hn z j : ℂ)) * E.hBarC * E.dC := by
        rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [hexp, hfirst, E.hhBar_sum_eq, E.hAd_sum_eq, hA_sum]; ring
    rw [hT1_exp, hT2_exp, hAhd]; ring
  have hgam_eq : E.gamM * E.Vm = E.gam * E.V := by unfold gamM gam vm v; field_simp [E.A_pos.ne', E.kR_pos.ne', E.V_pos.ne', E.Vm_pos.ne']
  have hgamC : (E.gam : ℂ) * (E.V : ℂ) = (E.gamM : ℂ) * (E.Vm : ℂ) := by exact_mod_cast hgam_eq.symm
  have hg : (E.gam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 E.gam_pos.ne'
  refine ⟨uBd, huBd_norm, hm_decomp, hconv, ?_⟩
  rw [← hmain_id]
  calc ((E.gam * E.V : ℝ) : ℂ) * (mM - ((rVal / E.gam : ℝ) : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC))
      = (E.gam : ℂ) * (E.V : ℂ) * mM - ((E.gam : ℂ) * ((rVal : ℂ) / (E.gam : ℂ))) * (E.V : ℂ) * E.muC * ((E.RVal : ℂ) - (E.hVal : ℂ) * E.yC) := by
        push_cast; ring
    _ = _ := by rw [hgamC, mul_div_cancel₀ _ hg]

end EscapeData

end C42a
