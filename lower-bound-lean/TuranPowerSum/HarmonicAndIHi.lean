module

public import TuranPowerSum.EscapeIndex


@[expose] public section

namespace C42a

open scoped BigOperators

private def cHarmNum : ℕ → ℕ
  | 0 => 1
  | m + 1 => cHarmNum m * (3 * (m + 1) + 2)

private def cHarmDen : ℕ → ℕ
  | 0 => 1
  | m + 1 => cHarmDen m * (3 * (m + 1))

private lemma cHarmDen_pos : ∀ m, 0 < cHarmDen m
  | 0 => by simp [cHarmDen]
  | m + 1 => Nat.mul_pos (cHarmDen_pos m) (by omega)

private lemma cHarm_eq_div : ∀ m, cHarm m = (cHarmNum m : ℝ) / (cHarmDen m : ℝ)
  | 0 => by simp [cHarm, cHarmNum, cHarmDen]
  | m + 1 => by
    rw [cHarm_succ, cHarm_eq_div m]
    simp only [cHarmNum, cHarmDen, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have hd : (0 : ℝ) < (cHarmDen m : ℝ) := by exact_mod_cast cHarmDen_pos m
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    field_simp [hd.ne', hm1.ne']

private lemma cHarmNat_19_bound :
    1000000 * (cHarmNum 19) ^ 3 * 40 ≤ 1371142 * (cHarmDen 19) ^ 3 * 400 * 39 := by
  decide +kernel

theorem cHarm_cube_le (m : ℕ) :
    (cHarm m) ^ 3 ≤ ((1371142 : ℝ) / 1000000) * ((m + 1 : ℕ) : ℝ) ^ 2 := by
  have h19 : ((cHarm 19) ^ 3 / (20 : ℝ) ^ 2) / (1 - 1 / (2 * (20 : ℝ))) ≤ 1371142 / 1000000 := by
    rw [cHarm_eq_div 19]
    have hd : (0 : ℝ) < (cHarmDen 19 : ℝ) := by exact_mod_cast cHarmDen_pos 19
    have hnat : (1000000 : ℝ) * (cHarmNum 19 : ℝ) ^ 3 * 40 ≤
        (1371142 : ℝ) * (cHarmDen 19 : ℝ) ^ 3 * 400 * 39 := by
      exact_mod_cast cHarmNat_19_bound
    rw [div_pow]
    have h1 : (((cHarmNum 19 : ℝ) ^ 3 / (cHarmDen 19 : ℝ) ^ 3) / (20 : ℝ) ^ 2) /
        (1 - 1 / (2 * (20 : ℝ))) =
        ((cHarmNum 19 : ℝ) ^ 3 * 40) / ((cHarmDen 19 : ℝ) ^ 3 * 400 * 39) := by
      field_simp [hd.ne']; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hquot : (cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 1371142 / 1000000 := by
    by_cases hm : m ≤ 19
    · have h1 := cHarm_ratio_le_of_le hm
      have h2 : (cHarm 19) ^ 3 / (20 : ℝ) ^ 2 ≤
          ((cHarm 19) ^ 3 / (20 : ℝ) ^ 2) / (1 - 1 / (2 * (20 : ℝ))) := by
        have hbase : 0 ≤ (cHarm 19) ^ 3 / (20 : ℝ) ^ 2 :=
          div_nonneg (pow_nonneg (cHarm_pos 19).le 3) (sq_nonneg _)
        rw [le_div_iff₀ (by norm_num)]; nlinarith
      exact le_trans h1 (le_trans h2 h19)
    · have h1 := tail_prod_bound m (by omega)
      have hden_pos : (0 : ℝ) < 1 - 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by
        have : (20 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ m + 1)
        have : 1 / (2 * ((m + 1 : ℕ) : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have hden_le : 1 - 1 / (2 * ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
        have : 0 ≤ 1 / (2 * ((m + 1 : ℕ) : ℝ)) := by positivity
        linarith
      have hbase : 0 ≤ (cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2 :=
        div_nonneg (pow_nonneg (cHarm_pos m).le 3) (sq_nonneg _)
      have h2 : (cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤
          ((cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2) / (1 - 1 / (2 * ((m + 1 : ℕ) : ℝ))) := by
        rw [le_div_iff₀ hden_pos]; nlinarith
      exact le_trans h2 (le_trans h1 h19)
  rwa [div_le_iff₀ hm1_pos] at hquot

noncomputable def c0Real : ℝ :=
  (rVal + 15 / 100) / (2 / 3) + max (1 / (1 - rVal)) (2 / 1)

lemma c0Real_pos : 0 < c0Real := by
  unfold c0Real
  have h1 : 0 < (rVal + 15 / 100) / (2 / 3) := by positivity [rVal_pos]
  have h2 : (0 : ℝ) < 2 / 1 := by norm_num
  have h3 : (2 / 1 : ℝ) ≤ max (1 / (1 - rVal)) (2 / 1) := le_max_right _ _
  linarith

lemma c0Real_le_c0Hi : c0Real ≤ (c0Hi : ℝ) / SReal := by
  unfold c0Real c0Hi
  have h17 : (ivConst 15 100).Mem ((15 : ℝ) / 100) := by simpa using ivConst_mem 15 100 (by norm_num)
  have h23 : (ivConst 2 3).Mem ((2 : ℝ) / 3) := by simpa using ivConst_mem 2 3 (by norm_num)
  have h30 : (ivConst 2 1).Mem ((2 : ℝ) / 1) := by simpa using ivConst_mem 2 1 (by norm_num)
  have ht1 : (ivDivPos (ivAdd rIv (ivConst 15 100)) (ivConst 2 3)).Mem ((rVal + 15 / 100) / (2 / 3)) :=
    ivDivPos_mem (ivAdd_mem rIv_mem h17) h23 (by unfold ivConst floorDiv SC; norm_num)
  have hm1 : (ivDivPos oneIv (ivSub oneIv rIv)).Mem (1 / (1 - rVal)) :=
    ivDivPos_mem oneIv_mem (ivSub_mem oneIv_mem rIv_mem) (by unfold oneIv ivSub rIv rHi SC; norm_num)
  have hmax : max (1 / (1 - rVal)) (2 / 1) ≤
      ((max (ivDivPos oneIv (ivSub oneIv rIv)).hi (ivConst 2 1).hi : Int) : ℝ) / SReal := by
    rw [Int.cast_max, max_le_iff]
    exact ⟨le_trans hm1.2 (div_le_div_of_nonneg_right (le_max_left _ _) SReal_pos.le),
           le_trans h30.2 (div_le_div_of_nonneg_right (le_max_right _ _) SReal_pos.le)⟩
  simp only [Int.cast_add, add_div]; linarith [ht1.2, hmax]

private lemma alpha_2_3_bound : rVal * (rVal + 15 / 100) + Real.sqrt xiVal ≤ 2 / 3 := by
  have hr_le : rVal ≤ 708 / 1000 := by
    have hsq : rVal ^ 2 ≤ (708 / 1000 : ℝ) ^ 2 := by rw [rVal_sq]; norm_num
    nlinarith [rVal_pos]
  have hxi_le : Real.sqrt xiVal ≤ 58 / 1000 := by
    rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; unfold xiVal qVal; norm_num
  have hmul : rVal * (rVal + 15 / 100) = 1 / 2 + (15 / 100) * rVal := by nlinarith [rVal_mul_self]
  linarith

section HarmonicSound

variable {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)

theorem inv_k_le_rational {k : ℕ} (hk2 : 2 ≤ k)
    (hXpos : ∀ j < k, 0 < XSeq hn z j)
    (hdel : ∀ j < k, 1 - rVal ≤ deltaSeq hn z j ∧ deltaSeq hn z j ≤ deltaSeq hn z (k - 1))
    (heta_nn : ∀ j, 1 ≤ j → j < k → 0 ≤ etaSeq hn z j)
    (heta_sum : 1 - rVal + ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j ≤ deltaSeq hn z (k - 1))
    (hRad : ∀ j, 1 ≤ j → j < k →
      ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
        xiVal * ASeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j) :
    1 / (k : ℝ) ≤
      Real.sqrt ((c0Real * (XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal)) ^ 3 *
        ((1371142 : ℝ) / 1000000)) := by
  set A := ASeq hn z (k - 1)
  set t := XSeq hn z (k - 1) / A - rVal
  have hA_pos : 0 < A := ASeq_pos hn z (k - 1)
  have htA_eq : t * A = deltaSeq hn z (k - 1) := by
    show (XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal) * ASeq hn z (k - 1) =
        XSeq hn z (k - 1) - rVal * ASeq hn z (k - 1)
    rw [sub_mul, div_mul_cancel₀ _ hA_pos.ne']
  have ht_pos : 0 < t := by
    have hd := (hdel (k - 1) (by omega)).1
    exact pos_of_mul_pos_left (by linarith [rVal_lt_one] : 0 < t * A) hA_pos.le
  have hA_step : ∀ j, 1 ≤ j → j < k →
      ASeq hn z j ≤ (1 + (2 / 3 : ℝ) / (j : ℝ)) * ASeq hn z (j - 1) +
        (rVal + 15 / 100) * t * A / (j : ℝ) + (10 / 3 : ℝ) * etaSeq hn z j := by
    intro j hj1 hjk
    have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hX_nn : 0 ≤ XSeq hn z (j - 1) := (hXpos (j - 1) (by omega)).le
    have hAj1_nn : 0 ≤ ASeq hn z (j - 1) := (ASeq_pos hn z (j - 1)).le
    have he_nn : 0 ≤ etaSeq hn z j := heta_nn j hj1 hjk
    have hrad_j := hRad j hj1 hjk
    set R := Real.sqrt xiVal * ASeq hn z (j - 1) +
        ((15 / 100 : ℝ) * XSeq hn z (j - 1) + (10 / 3 : ℝ) * (j : ℝ) * etaSeq hn z j)
    have hR_nn : 0 ≤ R := by positivity
    have hsq_rhs : xiVal * ASeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j ≤ R ^ 2 := by
      have h1 : (Real.sqrt xiVal * ASeq hn z (j - 1)) ^ 2 = xiVal * ASeq hn z (j - 1) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt xiVal_pos.le]
      have h2 : 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j ≤
          ((15 / 100 : ℝ) * XSeq hn z (j - 1) + (10 / 3 : ℝ) * (j : ℝ) * etaSeq hn z j) ^ 2 := by
        nlinarith [sq_nonneg ((15 / 100 : ℝ) * XSeq hn z (j - 1) - (10 / 3 : ℝ) * (j : ℝ) * etaSeq hn z j)]
      have hcross : 0 ≤ 2 * (Real.sqrt xiVal * ASeq hn z (j - 1)) *
          ((15 / 100 : ℝ) * XSeq hn z (j - 1) + (10 / 3 : ℝ) * (j : ℝ) * etaSeq hn z j) := by positivity
      dsimp only [R]; rw [add_sq, h1]; linarith [h2, hcross]
    have hlin : (j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1) ≤ R :=
      le_of_sq_le_sq (le_trans hrad_j hsq_rhs) hR_nn
    have hX_le : XSeq hn z (j - 1) ≤ rVal * ASeq hn z (j - 1) + t * A := by
      have hd := (hdel (j - 1) (by omega)).2; rw [← htA_eq] at hd; unfold deltaSeq at hd; linarith
    have hja : (j : ℝ) * aSeq hn z j ≤
        (2 / 3 : ℝ) * ASeq hn z (j - 1) + (rVal + 15 / 100) * t * A + (10 / 3 : ℝ) * (j : ℝ) * etaSeq hn z j := by
      have halph := mul_le_mul_of_nonneg_right alpha_2_3_bound hAj1_nn
      have h1 := mul_le_mul_of_nonneg_left hX_le (by positivity [rVal_pos] : 0 ≤ rVal + 15 / 100)
      dsimp only [R] at hlin; linarith
    have haj : aSeq hn z j ≤
        (2 / 3 : ℝ) / (j : ℝ) * ASeq hn z (j - 1) + (rVal + 15 / 100) * t * A / (j : ℝ) +
          (10 / 3 : ℝ) * etaSeq hn z j := by
      have hmul : (j : ℝ) * aSeq hn z j ≤ (j : ℝ) * ((2 / 3 : ℝ) / (j : ℝ) * ASeq hn z (j - 1) +
            (rVal + 15 / 100) * t * A / (j : ℝ) + (10 / 3 : ℝ) * etaSeq hn z j) := by
        calc (j : ℝ) * aSeq hn z j
            ≤ (2 / 3 : ℝ) * ASeq hn z (j - 1) + (rVal + 15 / 100) * t * A + (10 / 3 : ℝ) * (j : ℝ) * etaSeq hn z j := hja
          _ = _ := by field_simp [hjR.ne']
      exact le_of_mul_le_mul_left hmul hjR
    have hAs : ASeq hn z j = ASeq hn z (j - 1) + aSeq hn z j := by
      have h1 : j = (j - 1) + 1 := by omega
      conv_lhs => rw [h1, ASeq_succ]; rw [← h1]
    linarith
  have htel : ∀ m, m < k →
      ASeq hn z m / cHarm m ≤
        1 + (3 / 2 : ℝ) * (rVal + 15 / 100) * t * A * (1 - 1 / cHarm m) +
          (2 / 1 : ℝ) * ∑ j ∈ Finset.Ico 1 (m + 1), etaSeq hn z j := by
    intro m hmk; induction m with
    | zero => simp [ASeq_zero, cHarm]
    | succ p ih =>
      have hih := ih (by omega)
      have hst := hA_step (p + 1) (by omega) hmk; simp only [Nat.add_sub_cancel] at hst
      have hcp_pos : 0 < cHarm p := cHarm_pos p
      have hcp1_pos : 0 < cHarm (p + 1) := cHarm_pos (p + 1)
      have hp1R : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
      have hpos : (0 : ℝ) < 1 + (2 / 3 : ℝ) / ((p + 1 : ℕ) : ℝ) := by positivity
      have h1_ratio : (1 + (2 / 3 : ℝ) / ((p + 1 : ℕ) : ℝ)) * ASeq hn z p / cHarm (p + 1) =
          ASeq hn z p / cHarm p := by rw [cHarm_succ]; field_simp [hcp_pos.ne', hpos.ne']
      have h2_tel : 1 / (((p + 1 : ℕ) : ℝ) * cHarm (p + 1)) =
          (3 / 2 : ℝ) * (1 / cHarm p - 1 / cHarm (p + 1)) := by
        rw [cHarm_succ]; field_simp [hcp_pos.ne', hp1R.ne', hpos.ne']; ring
      have h3_eta : (10 / 3 : ℝ) * etaSeq hn z (p + 1) / cHarm (p + 1) ≤ (2 / 1 : ℝ) * etaSeq hn z (p + 1) := by
        have hc53 := cHarm_ge_five_thirds (m := p + 1) (by omega)
        have he_nn := heta_nn (p + 1) (by omega) hmk
        rw [div_le_iff₀ hcp1_pos]; nlinarith
      have hdiv_step : ASeq hn z (p + 1) / cHarm (p + 1) ≤
          ASeq hn z p / cHarm p + (3 / 2 : ℝ) * (rVal + 15 / 100) * t * A * (1 / cHarm p - 1 / cHarm (p + 1)) +
            (2 / 1 : ℝ) * etaSeq hn z (p + 1) := by
        have h1 := div_le_div_of_nonneg_right hst hcp1_pos.le
        rw [add_div, add_div, h1_ratio] at h1
        have h2 : (rVal + 15 / 100) * t * A / ((p + 1 : ℕ) : ℝ) / cHarm (p + 1) =
            (3 / 2 : ℝ) * (rVal + 15 / 100) * t * A * (1 / cHarm p - 1 / cHarm (p + 1)) := by
          rw [div_div, ← mul_one_div, h2_tel]; ring
        linarith
      have hIco : Finset.Ico 1 (p + 1 + 1) = insert (p + 1) (Finset.Ico 1 (p + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]; linarith
  have hfin := htel (k - 1) (by omega)
  have hk_sub : k - 1 + 1 = k := by omega
  rw [hk_sub] at hfin
  have h1c_le : 1 - 1 / cHarm (k - 1) ≤ 1 := by
    have : 0 < 1 / cHarm (k - 1) := div_pos zero_lt_one (cHarm_pos (k - 1)); linarith
  have h1_c_term : (3 / 2 : ℝ) * (rVal + 15 / 100) * t * A * (1 - 1 / cHarm (k - 1)) ≤
      (rVal + 15 / 100) / (2 / 3) * (t * A) := by
    have h1 := mul_le_mul_of_nonneg_left h1c_le (by positivity [rVal_pos] : 0 ≤ (3 / 2 : ℝ) * (rVal + 15 / 100) * t * A)
    linarith
  set M := max (1 / (1 - rVal)) (2 / 1)
  have h1mr_pos : 0 < 1 - rVal := by linarith [rVal_lt_one]
  have h1_le_M : 1 ≤ M * (1 - rVal) := by
    have := mul_le_mul_of_nonneg_right (le_max_left (1 / (1 - rVal)) (2 / 1)) h1mr_pos.le
    rwa [div_mul_cancel₀ _ h1mr_pos.ne'] at this
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j :=
    Finset.sum_nonneg fun j hj => heta_nn j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
  have h30_le_M : (2 / 1 : ℝ) * ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j ≤ M * ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hsum_nn
  have hM_nn : 0 ≤ M := le_trans (by norm_num) (le_max_right _ _)
  have hM_comb : 1 + (2 / 1 : ℝ) * ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j ≤ M * (t * A) := by
    calc 1 + (2 / 1 : ℝ) * ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j
        ≤ M * (1 - rVal) + M * ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j := by linarith
      _ = M * (1 - rVal + ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j) := by ring
      _ ≤ M * deltaSeq hn z (k - 1) := mul_le_mul_of_nonneg_left heta_sum hM_nn
      _ = M * (t * A) := by rw [htA_eq]
  have hA_div_c : A / cHarm (k - 1) ≤ c0Real * t * A := by
    have hc0_eq : c0Real = (rVal + 15 / 100) / (2 / 3) + M := rfl
    rw [hc0_eq]
    have hfin' : A / cHarm (k - 1) ≤
        1 + (3 / 2 : ℝ) * (rVal + 15 / 100) * t * A * (1 - 1 / cHarm (k - 1)) +
          (2 / 1 : ℝ) * ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j := hfin
    have hsum_eq : (rVal + 15 / 100) / (2 / 3) * (t * A) + M * (t * A) =
        ((rVal + 15 / 100) / (2 / 3) + M) * t * A := by ring
    linarith [hfin', h1_c_term, hM_comb, hsum_eq]
  have hinv_c : 1 / cHarm (k - 1) ≤ c0Real * t := by
    have h1 : A * (1 / cHarm (k - 1)) ≤ A * (c0Real * t) := by
      calc A * (1 / cHarm (k - 1)) = A / cHarm (k - 1) := by ring
        _ ≤ c0Real * t * A := hA_div_c
        _ = A * (c0Real * t) := by ring
    exact le_of_mul_le_mul_left h1 hA_pos
  have hcube_le : (1 / cHarm (k - 1)) ^ 3 ≤ (c0Real * t) ^ 3 :=
    pow_le_pow_left₀ (by positivity [cHarm_pos (k - 1)]) hinv_c 3
  have hc3 := cHarm_cube_le (k - 1); rw [hk_sub] at hc3
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hc3_pos : 0 < (cHarm (k - 1)) ^ 3 := pow_pos (cHarm_pos (k - 1)) 3
  have hsq_inv : (1 / (k : ℝ)) ^ 2 ≤ (c0Real * t) ^ 3 * ((1371142 : ℝ) / 1000000) := by
    have h1 : 1 / (((1371142 : ℝ) / 1000000) * (k : ℝ) ^ 2) ≤ 1 / (cHarm (k - 1)) ^ 3 := by
      rw [one_div_le_one_div (by positivity) hc3_pos]; exact hc3
    have h2 : (1 / cHarm (k - 1)) ^ 3 = 1 / (cHarm (k - 1)) ^ 3 := by rw [div_pow, one_pow]
    have h3 : 1 / (((1371142 : ℝ) / 1000000) * (k : ℝ) ^ 2) ≤ (c0Real * t) ^ 3 := by linarith
    have h4 : (1 / (k : ℝ)) ^ 2 = ((1371142 : ℝ) / 1000000) * (1 / (((1371142 : ℝ) / 1000000) * (k : ℝ) ^ 2)) := by
      field_simp [hkR.ne']
    nlinarith
  exact (Real.le_sqrt (by positivity) (by positivity [c0Real_pos])).2 hsq_inv

theorem inv_k_le_iHi_of_checkIHi {tHiNum iHi : Int} {t : ℝ} {k : ℕ}
    (hchk : checkIHi tHiNum iHi = true) (ht_pos : 0 < t)
    (ht_le : t ≤ (tHiNum : ℝ) / 1000000)
    (hinv : 1 / (k : ℝ) ≤ Real.sqrt ((c0Real * t) ^ 3 * ((1371142 : ℝ) / 1000000))) :
    1 / (k : ℝ) ≤ (iHi : ℝ) / SReal := by
  unfold checkIHi at hchk
  have hle_int : computeIHi (ivConst tHiNum 1000000) ≤ iHi := of_decide_eq_true hchk
  have htHi_mem : (ivConst tHiNum 1000000).Mem ((tHiNum : ℝ) / 1000000) := by
    simpa using ivConst_mem tHiNum 1000000 (by norm_num)
  have hu_mem : (ivMul (ivPt c0Hi) (ivConst tHiNum 1000000)).Mem
      (((c0Hi : ℝ) / SReal) * ((tHiNum : ℝ) / 1000000)) :=
    ivMul_mem (ivPt_mem c0Hi) htHi_mem
  set uVal : ℝ := ((c0Hi : ℝ) / SReal) * ((tHiNum : ℝ) / 1000000)
  have hu3_mem : (ivMul (ivMul (ivMul (ivPt c0Hi) (ivConst tHiNum 1000000))
      (ivMul (ivPt c0Hi) (ivConst tHiNum 1000000)))
      (ivMul (ivPt c0Hi) (ivConst tHiNum 1000000))).Mem (uVal ^ 3) := by
    have h3 : uVal ^ 3 = (uVal * uVal) * uVal := by ring
    rw [h3]; exact ivMul_mem (ivMul_mem hu_mem hu_mem) hu_mem
  have hprod_mem := ivMul_mem hu3_mem m3Iv_mem
  have hc0_le : c0Real ≤ (c0Hi : ℝ) / SReal := c0Real_le_c0Hi
  have hct_le : c0Real * t ≤ uVal := mul_le_mul hc0_le ht_le ht_pos.le (lt_of_lt_of_le c0Real_pos hc0_le).le
  have hrad_le : (c0Real * t) ^ 3 * ((1371142 : ℝ) / 1000000) ≤ uVal ^ 3 * ((1371142 : ℝ) / 1000000) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg c0Real_pos.le ht_pos.le) hct_le 3) (by norm_num)
  have huVal_nn : 0 ≤ uVal := le_trans (mul_nonneg c0Real_pos.le ht_pos.le) hct_le
  have hcomp_le : Real.sqrt (uVal ^ 3 * ((1371142 : ℝ) / 1000000)) ≤
      (computeIHi (ivConst tHiNum 1000000) : ℝ) / SReal :=
    (ivSqrtNN_mem_of_nonneg hprod_mem (by positivity)).2
  have hi_le : (computeIHi (ivConst tHiNum 1000000) : ℝ) / SReal ≤ (iHi : ℝ) / SReal :=
    div_le_div_of_nonneg_right (by exact_mod_cast hle_int) SReal_pos.le
  exact le_trans hinv (le_trans (Real.sqrt_le_sqrt hrad_le) (le_trans hcomp_le hi_le))

end HarmonicSound

end C42a
