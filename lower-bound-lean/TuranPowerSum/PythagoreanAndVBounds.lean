module

public import TuranPowerSum.EscapeDataBasics


@[expose] public section

namespace C42a

open scoped BigOperators

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

lemma M_eq_Ico : E.M = ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * aSeq hn z j := by
  unfold M
  have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 E.k) := by simp
  have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 E.k = Finset.range E.k := by
    ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]; have := E.hk2; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; simp

lemma sum_R1_le_Q0 :
    (1 / ((E.k : ℝ) * E.A)) *
      ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      E.Q0 := by
  have hsum_R1 :
      ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
        2 * xiVal * E.Vm - 2 * qVal ^ 2 * (1 + rVal) * (∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1)) +
          2 * ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j := by
    have h1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.Ico 1 E.k) =>
      E.hR1 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1
    have hs1 : ∑ j ∈ Finset.Ico 1 E.k, 2 * xiVal * XSeq hn z (j - 1) = 2 * xiVal * E.Vm := by rw [← Finset.mul_sum]; rfl
    have hs2 : ∑ j ∈ Finset.Ico 1 E.k, 2 * qVal ^ 2 * (1 + rVal) * deltaSeq hn z (j - 1) =
        2 * qVal ^ 2 * (1 + rVal) * ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) := by rw [← Finset.mul_sum]
    have hs3 : ∑ j ∈ Finset.Ico 1 E.k, 2 * (j : ℝ) * etaSeq hn z j =
        2 * ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs1, hs2, hs3] at h1; exact h1
  have hdel_sum : (E.k : ℝ) * E.A * max 0 (E.th - 1 / (E.k : ℝ)) * E.t ≤
      ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) := by
    have hbij : ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) = ∑ i ∈ Finset.range (E.k - 1), deltaSeq hn z i := by
      refine Finset.sum_bij (fun j _ => j - 1) (fun j hj => ?_) (fun j1 hj1 j2 hj2 h => ?_) (fun i hi => ?_) (fun _ _ => rfl)
      · simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · simp only [Finset.mem_Ico] at hj1 hj2; omega
      · simp only [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
    have hfull : ∑ i ∈ Finset.range (E.k - 1), deltaSeq hn z i = (∑ i ∈ Finset.range E.k, deltaSeq hn z i) - deltaSeq hn z (E.k - 1) := by
      have hk : E.k = (E.k - 1) + 1 := by have := E.hk2; omega
      conv_rhs => rw [hk, Finset.sum_range_succ, ← hk]; ring
    have hval : ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) = (E.k : ℝ) * E.A * (E.th - 1 / (E.k : ℝ)) * E.t := by
      rw [hbij, hfull, ← E.V_sub_rW_eq, E.V_sub_rW_eq_th, ← E.tA_eq]; field_simp [E.kR_pos.ne']
    have hnn : 0 ≤ ∑ j ∈ Finset.Ico 1 E.k, deltaSeq hn z (j - 1) := Finset.sum_nonneg fun j hj => by
      linarith [(E.hdel (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).1, rVal_lt_one]
    by_cases h0 : E.th - 1 / (E.k : ℝ) ≤ 0 <;> [rw [max_eq_left h0]; rw [max_eq_right (le_of_not_ge h0), hval]]
    simp [hnn]
  have heta_ub : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j ≤ ((E.k : ℝ) - 1) * (E.t * E.A) := by
    have h1 : ∑ j ∈ Finset.Ico 1 E.k, (j : ℝ) * etaSeq hn z j ≤ ∑ j ∈ Finset.Ico 1 E.k, ((E.k : ℝ) - 1) * etaSeq hn z j :=
      Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (le_sub_iff_add_le.2 (by exact_mod_cast (Finset.mem_Ico.1 hj).2))
        (E.heta_nn j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2)
    rw [← Finset.mul_sum] at h1
    have hsum_le : ∑ j ∈ Finset.Ico 1 E.k, etaSeq hn z j ≤ E.t * E.A := by rw [E.tA_eq]; linarith [E.heta_sum, rVal_lt_one]
    exact le_trans h1 (mul_le_mul_of_nonneg_left hsum_le (sub_nonneg.2 (by exact_mod_cast (by have := E.hk2; omega : 1 ≤ E.k))))
  have hcomb : ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      (E.k : ℝ) * E.A * E.Q0 := by
    have hVm : (E.k : ℝ) * E.A * E.vm = E.Vm := by unfold vm; exact mul_div_cancel₀ _ E.kA_pos.ne'
    have h1k : (E.k : ℝ) * (1 - 1 / (E.k : ℝ)) = (E.k : ℝ) - 1 := by rw [mul_sub, mul_one, mul_one_div_cancel E.kR_pos.ne']
    have hsub := mul_le_mul_of_nonneg_left hdel_sum (by positivity [rVal_pos] : 0 ≤ 2 * qVal ^ 2 * (1 + rVal))
    have hmul : (E.k : ℝ) * E.A * E.Q0 = 2 * xiVal * E.Vm + 2 * ((E.k : ℝ) - 1) * (E.t * E.A) -
        2 * qVal ^ 2 * (1 + rVal) * ((E.k : ℝ) * E.A * max 0 (E.th - 1 / (E.k : ℝ)) * E.t) := by
      unfold Q0; calc _ = 2 * xiVal * ((E.k : ℝ) * E.A * E.vm) + 2 * ((E.k : ℝ) * (1 - 1 / (E.k : ℝ))) * (E.t * E.A) -
          2 * qVal ^ 2 * (1 + rVal) * ((E.k : ℝ) * E.A * max 0 (E.th - 1 / (E.k : ℝ)) * E.t) := by ring
        _ = _ := by rw [hVm, h1k]
    linarith
  calc (1 / ((E.k : ℝ) * E.A)) *
        ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)
      ≤ (1 / ((E.k : ℝ) * E.A)) * ((E.k : ℝ) * E.A * E.Q0) := mul_le_mul_of_nonneg_left hcomb (one_div_nonneg.2 E.kA_pos.le)
    _ = E.Q0 := by rw [← mul_assoc, one_div_mul_cancel E.kA_pos.ne', one_mul]

theorem pythagorean_P1 :
    (1 / ((E.k : ℝ) * E.A)) *
      ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      E.remNum := by
  have hsum_zero : ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← E.M_eq_Ico]; change E.M - E.gamM * E.Vm = 0
    have hVm : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    have hM : E.M = (E.k : ℝ) * E.A * E.mNorm := by unfold mNorm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
    have h1 : E.gamM * E.Vm = E.M := by rw [hVm]; calc (E.gamM * ((E.k : ℝ) * E.A * E.vm)) = (E.k : ℝ) * E.A * (E.gamM * E.vm) := by ring
      _ = (E.k : ℝ) * E.A * E.mNorm := by rw [E.gamM_mul_vm]
      _ = E.M := hM.symm
    linarith
  have hident :
      ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) =
        (∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1)) +
          (E.gamM - rVal) ^ 2 * E.Vm := by
    have hterm : ∀ j ∈ Finset.Ico 1 E.k,
        ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) =
          ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) +
            2 * (E.gamM - rVal) * ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) +
            (E.gamM - rVal) ^ 2 * XSeq hn z (j - 1) := by
      intro j hj
      have hXp : (XSeq hn z (j - 1)) ≠ 0 := (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).ne'
      field_simp [hXp]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsum_zero, mul_zero, add_zero]; rfl
  have hR1 := E.sum_R1_le_Q0
  rw [hident, mul_add] at hR1
  have hvm_eq : 1 / ((E.k : ℝ) * E.A) * ((E.gamM - rVal) ^ 2 * E.Vm) = (E.gamM - rVal) ^ 2 * E.vm := by
    unfold vm; ring
  unfold remNum; linarith

lemma remNum_nonneg : 0 ≤ E.remNum := by
  have h1 := E.pythagorean_P1
  have hnn : 0 ≤ (1 / ((E.k : ℝ) * E.A)) *
      ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - E.gamM * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) :=
    mul_nonneg (by positivity [E.kA_pos])
      (Finset.sum_nonneg fun j hj => div_nonneg (sq_nonneg _) (E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega)).le)
  linarith

lemma remVar_nonneg : 0 ≤ E.remVar := div_nonneg E.remNum_nonneg E.v_pos.le

theorem v_step_bounds {vh tHi iHi : ℝ}
    (hv_le : E.v ≤ vh) (ht_le : E.t ≤ tHi) (hi_le : 1 / (E.k : ℝ) ≤ iHi) :
    let dv := Real.sqrt (vh * (2 * xiVal * vh + 2 * tHi))
    (1 - dv) / (rVal + 1 / rVal) ≤ E.v ∧
      E.v ≤ (1 + dv + tHi / rVal + rVal * (rVal + tHi) * iHi) / (rVal + 1 / rVal) := by
  intro dv
  have hcs := weighted_cauchy_schwarz_sq (Finset.Ico 1 E.k) (fun j => XSeq hn z (j - 1)) (fun _ => (1 : ℝ))
    (fun j => (j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1))
    (fun j hj => E.hXpos (j - 1) (by have := (Finset.mem_Ico.1 hj).2; omega))
  have hlhs : ∑ j ∈ Finset.Ico 1 E.k, (1 : ℝ) * ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) =
      E.M - rVal * E.Vm := by
    simp only [one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← E.M_eq_Ico]; rfl
  have hr1 : ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1) * (1 : ℝ) ^ 2 = E.Vm := by simp [Vm]
  rw [hlhs, hr1] at hcs
  have hQ0_le : E.Q0 ≤ 2 * xiVal * vh + 2 * tHi := by
    unfold Q0
    have hvm_le : E.vm ≤ vh := le_trans E.vm_le_v hv_le
    have hsub_nn : 0 ≤ 2 * qVal ^ 2 * (1 + rVal) * max 0 (E.th - 1 / (E.k : ℝ)) * E.t := by
      have : 0 ≤ max 0 (E.th - 1 / (E.k : ℝ)) := le_max_left _ _; positivity [rVal_pos, E.t_pos]
    have h1k : 1 - 1 / (E.k : ℝ) ≤ 1 := by have : 0 < 1 / (E.k : ℝ) := div_pos zero_lt_one E.kR_pos; linarith
    have hxi := xiVal_pos.le; nlinarith [E.t_pos]
  have hsum_le : ∑ j ∈ Finset.Ico 1 E.k, ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      (E.k : ℝ) * E.A * E.Q0 := by
    have h1 := mul_le_mul_of_nonneg_left E.sum_R1_le_Q0 E.kA_pos.le
    rwa [← mul_assoc, mul_one_div_cancel E.kA_pos.ne', one_mul] at h1
  have hvh_pos : 0 < vh := lt_of_lt_of_le E.v_pos hv_le
  have hdiff_sq : ((E.M - rVal * E.Vm) / ((E.k : ℝ) * E.A)) ^ 2 ≤ dv ^ 2 := by
    have htHi_nn : 0 ≤ tHi := le_trans E.t_pos.le ht_le
    rw [Real.sq_sqrt (by positivity [xiVal_pos, hvh_pos])]
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos E.kA_pos)]
    have hVm_le : E.Vm ≤ (E.k : ℝ) * E.A * vh := by
      have : E.Vm = (E.k : ℝ) * E.A * E.vm := by unfold vm; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
      rw [this]; exact mul_le_mul_of_nonneg_left (le_trans E.vm_le_v hv_le) E.kA_pos.le
    have hQ0_nn : 0 ≤ E.Q0 := by
      have h1 := E.remNum_nonneg; unfold remNum at h1
      nlinarith [mul_nonneg (sq_nonneg (E.gamM - rVal)) E.vm_pos.le]
    calc (E.M - rVal * E.Vm) ^ 2
        ≤ E.Vm * ((E.k : ℝ) * E.A * E.Q0) := le_trans hcs (mul_le_mul_of_nonneg_left hsum_le E.Vm_pos.le)
      _ ≤ ((E.k : ℝ) * E.A * vh) * ((E.k : ℝ) * E.A * (2 * xiVal * vh + 2 * tHi)) :=
          mul_le_mul hVm_le (mul_le_mul_of_nonneg_left hQ0_le E.kA_pos.le)
            (mul_nonneg E.kA_pos.le hQ0_nn) (mul_nonneg E.kA_pos.le hvh_pos.le)
      _ = vh * (2 * xiVal * vh + 2 * tHi) * ((E.k : ℝ) * E.A) ^ 2 := by ring
  have habs : |(E.M - rVal * E.Vm) / ((E.k : ℝ) * E.A)| ≤ dv := by
    rw [← Real.sqrt_sq_eq_abs]; have := Real.sqrt_le_sqrt hdiff_sq; rwa [Real.sqrt_sq (Real.sqrt_nonneg _)] at this
  have hlin_id : (E.M - rVal * E.Vm) / ((E.k : ℝ) * E.A) =
      1 - (rVal + 1 / rVal) * E.v + E.th * E.t / rVal + rVal * E.s / (E.k : ℝ) := by
    have h1 : (E.M - rVal * E.Vm) / ((E.k : ℝ) * E.A) = E.mNorm - rVal * E.vm := by unfold mNorm vm; ring
    rw [h1, E.mNorm_eq, E.vm_eq]; ring
  rw [hlin_id, abs_le] at habs
  have hden_pos : 0 < rVal + 1 / rVal := by positivity [rVal_pos]
  constructor
  · rw [div_le_iff₀ hden_pos]
    have hth_nn : 0 ≤ E.th * E.t / rVal := by have := E.th_mem.1; positivity [rVal_pos, E.t_pos]
    have hsk_nn : 0 ≤ rVal * E.s / (E.k : ℝ) := by positivity [rVal_pos, E.s_pos, E.kR_pos]
    linarith [habs.2]
  · rw [le_div_iff₀ hden_pos]
    have hth_ub : E.th * E.t / rVal ≤ tHi / rVal := by
      have h1 : E.th * E.t ≤ 1 * tHi := mul_le_mul E.th_mem.2 ht_le E.t_pos.le zero_le_one
      rw [one_mul] at h1; exact div_le_div_of_nonneg_right h1 rVal_pos.le
    have hsk_ub : rVal * E.s / (E.k : ℝ) ≤ rVal * (rVal + tHi) * iHi := by
      have hs_le : E.s ≤ rVal + tHi := by rw [E.s_eq]; linarith
      have h1 := mul_le_mul hs_le hi_le (by positivity [E.kR_pos]) (by linarith [E.s_pos])
      calc rVal * E.s / (E.k : ℝ) = rVal * (E.s * (1 / (E.k : ℝ))) := by ring
        _ ≤ rVal * ((rVal + tHi) * iHi) := mul_le_mul_of_nonneg_left h1 rVal_pos.le
        _ = rVal * (rVal + tHi) * iHi := by ring
    linarith [habs.1]

private lemma v_dv_le_hi {tHiNum vh : Int} (ht_le : E.t ≤ (tHiNum : ℝ) / 1000000)
    (hv_le : E.v ≤ (vh : ℝ) / SReal) :
    Real.sqrt (((vh : ℝ) / SReal) * (2 * xiVal * ((vh : ℝ) / SReal) + 2 * ((tHiNum : ℝ) / 1000000))) ≤
      ((ivSqrtNN (ivMul (ivPt vh)
        (ivAdd (ivMul twoIv (ivMul xiIv (ivPt vh))) (ivMul twoIv (ivConst tHiNum 1000000))))).hi : ℝ) / SReal := by
  have htHi_mem : (ivConst tHiNum 1000000).Mem ((tHiNum : ℝ) / 1000000) := by
    simpa using ivConst_mem tHiNum 1000000 (by norm_num)
  have hvh_pos : 0 < (vh : ℝ) / SReal := lt_of_lt_of_le E.v_pos hv_le
  have htHi_pos : 0 < (tHiNum : ℝ) / 1000000 := lt_of_lt_of_le E.t_pos ht_le
  have hinner_mem : (ivMul (ivPt vh)
      (ivAdd (ivMul twoIv (ivMul xiIv (ivPt vh))) (ivMul twoIv (ivConst tHiNum 1000000)))).Mem
      (((vh : ℝ) / SReal) * (2 * xiVal * ((vh : ℝ) / SReal) + 2 * ((tHiNum : ℝ) / 1000000))) := by
    convert ivMul_mem (ivPt_mem vh)
      (ivAdd_mem (ivMul_mem twoIv_mem (ivMul_mem xiIv_mem (ivPt_mem vh))) (ivMul_mem twoIv_mem htHi_mem)) using 1
    unfold xiVal qVal; ring
  exact (ivSqrtNN_mem_of_nonneg hinner_mem (by positivity [xiVal_pos])).2

lemma vUpperStepOk_sound {tHiNum iHi vhPrev vhNext : Int}
    (hok : vUpperStepOk (ivConst tHiNum 1000000) iHi vhPrev vhNext = true)
    (ht_le : E.t ≤ (tHiNum : ℝ) / 1000000) (hi_le : 1 / (E.k : ℝ) ≤ (iHi : ℝ) / SReal)
    (hv_le : E.v ≤ (vhPrev : ℝ) / SReal) : E.v ≤ (vhNext : ℝ) / SReal := by
  unfold vUpperStepOk at hok; dsimp only at hok
  set tHiIv := ivConst tHiNum 1000000
  have htHi_mem : tHiIv.Mem ((tHiNum : ℝ) / 1000000) := by simpa [tHiIv] using ivConst_mem tHiNum 1000000 (by norm_num)
  have hstep := (E.v_step_bounds hv_le ht_le hi_le).2
  have hdv_le := E.v_dv_le_hi ht_le hv_le
  have hsHi_ge : rVal + (tHiNum : ℝ) / 1000000 ≤ ((rIv.hi + tHiIv.hi : Int) : ℝ) / SReal := by
    rw [Int.cast_add, add_div]; linarith [rIv_mem.2, htHi_mem.2]
  have htDiv_le := (ivDivPos_mem htHi_mem rIv_mem (by unfold rIv rLo; norm_num)).2
  have hrsi_le : rVal * (rVal + (tHiNum : ℝ) / 1000000) * ((iHi : ℝ) / SReal) ≤
      ((ivMul rIv (ivMul (ivPt (rIv.hi + tHiIv.hi)) (ivPt iHi))).hi : ℝ) / SReal := by
    have h1 := ivMul_mem rIv_mem (ivMul_mem (ivPt_mem (rIv.hi + tHiIv.hi)) (ivPt_mem iHi))
    have hsi_nn : 0 ≤ (iHi : ℝ) / SReal := le_trans (by positivity [E.kR_pos]) hi_le
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsHi_ge hsi_nn) rVal_pos.le
    linarith [h1.2]
  set numHi : Int := SC + (ivSqrtNN (ivMul (ivPt vhPrev)
      (ivAdd (ivMul twoIv (ivMul xiIv (ivPt vhPrev))) (ivMul twoIv tHiIv)))).hi +
      (ivDivPos tHiIv rIv).hi + (ivMul rIv (ivMul (ivPt (rIv.hi + tHiIv.hi)) (ivPt iHi))).hi
  have hnum_le : 1 + Real.sqrt (((vhPrev : ℝ) / SReal) * (2 * xiVal * ((vhPrev : ℝ) / SReal) +
      2 * ((tHiNum : ℝ) / 1000000))) + ((tHiNum : ℝ) / 1000000) / rVal +
      rVal * (rVal + (tHiNum : ℝ) / 1000000) * ((iHi : ℝ) / SReal) ≤ (numHi : ℝ) / SReal := by
    have hSC : (SC : ℝ) / SReal = 1 := div_self SReal_pos.ne'
    dsimp only [numHi]; simp only [Int.cast_add, add_div]; linarith
  have hden_pos : 0 < rVal + 1 / rVal := by positivity [rVal_pos]
  have hdiv_mem := ivDivPos_mem (ivPt_mem numHi) denomVIv_mem
    (by unfold denomVIv ivAdd ivDivPos rIv oneIv rLo rHi floorDiv SC; norm_num)
  have hnext_ge : ((ivDivPos (ivPt numHi) denomVIv).hi : ℝ) / SReal ≤ (vhNext : ℝ) / SReal :=
    div_le_div_of_nonneg_right (by exact_mod_cast of_decide_eq_true hok) SReal_pos.le
  exact le_trans hstep (le_trans (le_trans (div_le_div_of_nonneg_right hnum_le hden_pos.le) hdiv_mem.2) hnext_ge)

lemma vLowerOk_sound {tHiNum vh vLo : Int}
    (hok : vLowerOk (ivConst tHiNum 1000000) vh vLo = true)
    (ht_le : E.t ≤ (tHiNum : ℝ) / 1000000) (hv_le : E.v ≤ (vh : ℝ) / SReal) :
    0 < vLo ∧ (vLo : ℝ) / SReal ≤ E.v := by
  unfold vLowerOk at hok; dsimp only at hok
  obtain ⟨hvLo_pos, hle_int⟩ := of_decide_eq_true hok
  refine ⟨hvLo_pos, ?_⟩
  have hstep := (E.v_step_bounds hv_le ht_le (le_refl (1 / (E.k : ℝ)))).1
  have hdv_le := E.v_dv_le_hi ht_le hv_le
  set dvInt : Int := (ivSqrtNN (ivMul (ivPt vh)
      (ivAdd (ivMul twoIv (ivMul xiIv (ivPt vh))) (ivMul twoIv (ivConst tHiNum 1000000))))).hi
  have hnum_ge : ((SC - dvInt : Int) : ℝ) / SReal ≤ 1 -
      Real.sqrt (((vh : ℝ) / SReal) * (2 * xiVal * ((vh : ℝ) / SReal) + 2 * ((tHiNum : ℝ) / 1000000))) := by
    have hSC : (SC : ℝ) / SReal = 1 := div_self SReal_pos.ne'
    rw [Int.cast_sub, sub_div]; linarith
  have hdiv_mem := ivDivPos_mem (ivPt_mem (SC - dvInt)) denomVIv_mem
    (by unfold denomVIv ivAdd ivDivPos rIv oneIv rLo rHi floorDiv SC; norm_num)
  have hlo_le : (vLo : ℝ) / SReal ≤ ((ivDivPos (ivPt (SC - dvInt)) denomVIv).lo : ℝ) / SReal :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle_int) SReal_pos.le
  exact le_trans hlo_le (le_trans hdiv_mem.1 (le_trans (div_le_div_of_nonneg_right hnum_ge (by positivity [rVal_pos] : 0 < rVal + 1 / rVal).le) hstep))

private lemma checkVChain_sound (E : EscapeData hn z) {tHiNum iHi vLo : Int} :
    ∀ (chain : List Int) (vhCur : Int),
      checkVChain (ivConst tHiNum 1000000) iHi vhCur chain vLo = true →
      E.t ≤ (tHiNum : ℝ) / 1000000 → 1 / (E.k : ℝ) ≤ (iHi : ℝ) / SReal → E.v ≤ (vhCur : ℝ) / SReal →
      0 < vLo ∧ (vLo : ℝ) / SReal ≤ E.v ∧ E.v ≤ ((chain.getLastD vhCur : Int) : ℝ) / SReal
  | [], vhCur, hchk, ht_le, _, hv_le => by
    simp only [checkVChain] at hchk
    obtain ⟨hpos, hlo⟩ := E.vLowerOk_sound hchk ht_le hv_le; exact ⟨hpos, hlo, hv_le⟩
  | vhNext :: rest, vhCur, hchk, ht_le, hi_le, hv_le => by
    simp only [checkVChain, Bool.and_eq_true] at hchk
    have hrec := checkVChain_sound E rest vhNext hchk.2 ht_le hi_le (E.vUpperStepOk_sound hchk.1 ht_le hi_le hv_le)
    cases rest <;> exact hrec

theorem checkVBounds_sound {tHiNum iHi vLo vHi : Int} {vChain : List Int}
    (hok : checkVBounds tHiNum iHi vLo vHi vChain = true)
    (ht_le : E.t ≤ (tHiNum : ℝ) / 1000000) (hi_le : 1 / (E.k : ℝ) ≤ (iHi : ℝ) / SReal) :
    0 < vLo ∧ (vLo : ℝ) / SReal ≤ E.v ∧ E.v ≤ (vHi : ℝ) / SReal := by
  unfold checkVBounds at hok; dsimp only at hok
  have htHi_mem : (ivConst tHiNum 1000000).Mem ((tHiNum : ℝ) / 1000000) := by
    simpa using ivConst_mem tHiNum 1000000 (by norm_num)
  have hv0 : E.v ≤ ((rIv.hi + (ivConst tHiNum 1000000).hi : Int) : ℝ) / SReal := by
    rw [Int.cast_add, add_div]; have hs : E.s ≤ rVal + (tHiNum : ℝ) / 1000000 := by rw [E.s_eq]; linarith
    linarith [E.v_le_s, rIv_mem.2, htHi_mem.2]
  have hres := checkVChain_sound E (vChain ++ [vHi]) (rIv.hi + (ivConst tHiNum 1000000).hi) hok ht_le hi_le hv0
  have hlast : (vChain ++ [vHi]).getLastD (rIv.hi + (ivConst tHiNum 1000000).hi) = vHi := by
    induction vChain with
    | nil => rfl
    | cons _ tl _ => simp [List.getLastD]
  rw [hlast] at hres; exact hres

end EscapeData

end C42a
