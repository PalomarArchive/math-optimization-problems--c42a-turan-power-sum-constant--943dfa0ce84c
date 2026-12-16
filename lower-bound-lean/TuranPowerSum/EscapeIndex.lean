module

public import TuranPowerSum.EscapePrefix
import TuranPowerSum.Slab46Part1


@[expose] public section

namespace C42a

open scoped BigOperators

section EscapeProof

variable {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)

theorem exists_escape_index (hz0 : z ⟨0, hn⟩ = 1)
    (hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal) :
    ∃ k : ℕ, 2 ≤ k ∧ k ≤ n - 1 ∧
      (∀ i, 1 ≤ i → i < k →
        rVal * aSeq hn z i * XSeq hn z (i - 1) ≤ (bSeq hn z i * star (CSeq hn z (i - 1))).re) ∧
      0 < (bSeq hn z k * star (CSeq hn z (k - 1))).re ∧
      (bSeq hn z k * star (CSeq hn z (k - 1))).re < rVal * aSeq hn z k * XSeq hn z (k - 1) ∧
      0 < aSeq hn z k ∧
      (∀ j < k, 0 < XSeq hn z j) ∧
      (∀ j, 1 ≤ j → j < k → XSeq hn z (j - 1) ≤ XSeq hn z j) ∧
      (∀ j < k, 1 - rVal ≤ deltaSeq hn z j ∧ deltaSeq hn z j ≤ deltaSeq hn z (k - 1)) ∧
      (∀ j, 1 ≤ j → j < k → 0 ≤ etaSeq hn z j) ∧
      (1 - rVal + ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j ≤ deltaSeq hn z (k - 1)) ∧
      (0 < XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal ∧
        XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal < (qVal - 1 / 2) / rVal) ∧
      (∀ j, 1 ≤ j → j < k →
        ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
          2 * xiVal * XSeq hn z (j - 1) - 2 * qVal ^ 2 * (1 + rVal) * deltaSeq hn z (j - 1) +
            2 * (j : ℝ) * etaSeq hn z j) ∧
      (∀ j, 1 ≤ j → j < k →
        ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
          xiVal * ASeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j) := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have h1 := hS 1 (Finset.mem_Icc.2 ⟨le_rfl, le_rfl⟩)
    have hps : powerSum z 1 = 1 := by unfold powerSum; rw [Fin.sum_univ_one, pow_one]; exact hz0
    rw [hps, norm_one] at h1; unfold qVal at h1; norm_num at h1
  have hex : ∃ m, 1 ≤ m ∧ m ≤ n ∧
      ¬ (rVal * aSeq hn z m * XSeq hn z (m - 1) ≤ (bSeq hn z m * star (CSeq hn z (m - 1))).re) := by
    by_contra hall; push Not at hall
    have hpre := prefix_invariants hn z n (fun i h1 h2 => hall i h1 h2) (n - 1) (by omega)
    have hN1 := norm_N1_le hn z hz0 hS (l := n) (by omega) le_rfl
    rw [bSeq_n, mul_zero, sub_zero] at hN1
    have hq_lt : qVal * ASeq hn z (n - 1) < XSeq hn z (n - 1) := hpre.2.2.1
    unfold XSeq at hq_lt; linarith
  classical
  let P : ℕ → Prop := fun m => 1 ≤ m ∧ m ≤ n ∧
    ¬ (rVal * aSeq hn z m * XSeq hn z (m - 1) ≤ (bSeq hn z m * star (CSeq hn z (m - 1))).re)
  let k := Nat.find hex
  have hk_spec : P k := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hkn : k ≤ n := hk_spec.2.1
  have hkesc : (bSeq hn z k * star (CSeq hn z (k - 1))).re < rVal * aSeq hn z k * XSeq hn z (k - 1) :=
    lt_of_not_ge hk_spec.2.2
  have hmin : ∀ i, 1 ≤ i → i < k →
      rVal * aSeq hn z i * XSeq hn z (i - 1) ≤ (bSeq hn z i * star (CSeq hn z (i - 1))).re := by
    intro i hi1 hik; by_contra hnot; exact Nat.find_min hex hik ⟨hi1, by omega, hnot⟩
  have hinv := prefix_invariants hn z (k - 1) (fun i hi1 hik1 => hmin i hi1 (by omega))
  have hinv_k1 := hinv (k - 1) le_rfl
  have hXk1_pos : 0 < XSeq hn z (k - 1) := hinv_k1.2.1
  have hN1k := norm_N1_le hn z hz0 hS hk1 hkn
  have hak_pos : 0 < aSeq hn z k := by
    have htri : XSeq hn z (k - 1) - (k : ℝ) * aSeq hn z k ≤ ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ := by
      have h1 := norm_sub_norm_le (CSeq hn z (k - 1)) ((k : ℂ) * bSeq hn z k)
      rw [norm_mul, Complex.norm_natCast] at h1; exact h1
    have hka : 0 < (k : ℝ) * aSeq hn z k := by linarith [hinv_k1.2.2.1]
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    exact pos_of_mul_pos_right hka hkR.le
  have hk_le_nm1 : k ≤ n - 1 := by
    by_contra hgt; have hkeq : k = n := by omega
    rw [hkeq, aSeq_n] at hak_pos; linarith
  have hre_pos : 0 < (bSeq hn z k * star (CSeq hn z (k - 1))).re := by
    by_contra hle; push Not at hle
    have hsq := complex_norm_sub_nat_sq (CSeq hn z (k - 1)) (bSeq hn z k) k
    have hka2 : 0 ≤ (k : ℝ) ^ 2 * aSeq hn z k ^ 2 := by positivity
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have h2l : 2 * (k : ℝ) * (bSeq hn z k * star (CSeq hn z (k - 1))).re ≤ 0 := by nlinarith
    have hge : XSeq hn z (k - 1) ^ 2 ≤ ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 := by
      change ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 =
          XSeq hn z (k - 1) ^ 2 + (k : ℝ) ^ 2 * aSeq hn z k ^ 2 -
            2 * (k : ℝ) * (bSeq hn z k * star (CSeq hn z (k - 1))).re at hsq
      linarith
    have hN1sq : ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 ≤ (qVal * ASeq hn z (k - 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hN1k 2
    have hqA_nn : 0 ≤ qVal * ASeq hn z (k - 1) := mul_nonneg (by unfold qVal; norm_num) (ASeq_pos hn z _).le
    nlinarith [hinv_k1.2.2.1]
  have hrX_lt_qA : rVal * XSeq hn z (k - 1) < qVal * ASeq hn z (k - 1) := by
    set u := (bSeq hn z k * star (CSeq hn z (k - 1))).re
    set v := (bSeq hn z k * star (CSeq hn z (k - 1))).im
    have huv : u ^ 2 + v ^ 2 = aSeq hn z k ^ 2 * XSeq hn z (k - 1) ^ 2 := by
      have h1 : ‖bSeq hn z k * star (CSeq hn z (k - 1))‖ ^ 2 = u ^ 2 + v ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [norm_mul, norm_star, mul_pow] at h1; exact h1.symm
    have hu_sq : u ^ 2 < (1 / 2) * (aSeq hn z k ^ 2 * XSeq hn z (k - 1) ^ 2) := by
      have h1 : u ^ 2 < (rVal * aSeq hn z k * XSeq hn z (k - 1)) ^ 2 := sq_lt_sq' (by linarith) hkesc
      have h2 : (rVal * aSeq hn z k * XSeq hn z (k - 1)) ^ 2 = rVal ^ 2 * (aSeq hn z k ^ 2 * XSeq hn z (k - 1) ^ 2) := by ring
      rw [h2, rVal_sq] at h1; exact h1
    have hv_sq : (1 / 2) * (aSeq hn z k ^ 2 * XSeq hn z (k - 1) ^ 2) < v ^ 2 := by linarith
    have hsq := complex_norm_sub_nat_sq (CSeq hn z (k - 1)) (bSeq hn z k) k
    have halg : ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 * aSeq hn z k ^ 2 =
        ((k : ℝ) * aSeq hn z k ^ 2 - u) ^ 2 + v ^ 2 := by
      change ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 =
          XSeq hn z (k - 1) ^ 2 + (k : ℝ) ^ 2 * aSeq hn z k ^ 2 - 2 * (k : ℝ) * u at hsq
      rw [hsq]; nlinarith
    have hgt : (1 / 2) * XSeq hn z (k - 1) ^ 2 * aSeq hn z k ^ 2 <
        ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 * aSeq hn z k ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) * aSeq hn z k ^ 2 - u)]
    have hgt2 : (1 / 2) * XSeq hn z (k - 1) ^ 2 < ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 :=
      lt_of_mul_lt_mul_right hgt (sq_pos_of_pos hak_pos).le
    have hN1sq : ‖CSeq hn z (k - 1) - (k : ℂ) * bSeq hn z k‖ ^ 2 ≤ (qVal * ASeq hn z (k - 1)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hN1k 2
    have hsq_lt : (rVal * XSeq hn z (k - 1)) ^ 2 < (qVal * ASeq hn z (k - 1)) ^ 2 := by
      rw [mul_pow, rVal_sq]; exact lt_of_lt_of_le hgt2 hN1sq
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (by unfold qVal; norm_num) (ASeq_pos hn z _).le) hsq_lt
  have hA_pos : 0 < ASeq hn z (k - 1) := ASeq_pos hn z (k - 1)
  have ht_pos : 0 < XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal := by
    rw [sub_pos, lt_div_iff₀ hA_pos]; have hd := hinv_k1.1; unfold deltaSeq at hd; linarith [rVal_lt_one]
  have ht_lt : XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal < (qVal - 1 / 2) / rVal := by
    have hs_lt : XSeq hn z (k - 1) / ASeq hn z (k - 1) < qVal / rVal := by
      rw [div_lt_div_iff₀ hA_pos rVal_pos]; linarith
    have hident : qVal / rVal - rVal = (qVal - 1 / 2) / rVal := by
      rw [sub_eq_iff_eq_add]; field_simp [rVal_pos.ne']; rw [Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hk2 : 2 ≤ k := by
    by_contra hlt; have hk_eq : k = 1 := by omega
    rw [hk_eq] at hrX_lt_qA; simp only [Nat.sub_self, XSeq_zero, ASeq_zero, mul_one] at hrX_lt_qA
    linarith [qVal_lt_rVal]
  have hdel_mono : ∀ a b, a ≤ b → b < k → deltaSeq hn z a ≤ deltaSeq hn z b := by
    intro a b hab hbk; induction b with
    | zero => rw [show a = 0 by omega]
    | succ m ih =>
      by_cases hle : a ≤ m
      · have h1 := ih hle (by omega)
        have hstep := (hinv (m + 1) (by omega)).2.2.2 (m + 1) (by omega) le_rfl
        simp only [Nat.add_sub_cancel] at hstep; linarith
      · rw [show a = m + 1 by omega]
  have heta_sum : 1 - rVal + ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j ≤ deltaSeq hn z (k - 1) := by
    have htel : ∀ m, 1 ≤ m → m ≤ k →
        deltaSeq hn z 0 + ∑ j ∈ Finset.Ico 1 m, etaSeq hn z j ≤ deltaSeq hn z (m - 1) := by
      intro m hm1 hmk; induction m with
      | zero => omega
      | succ p ihp =>
        by_cases hp0 : p = 0
        · subst hp0; simp
        · have h1 := ihp (by omega) (by omega)
          have hIco : Finset.Ico 1 (p + 1) = insert p (Finset.Ico 1 p) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          have hstep := (hinv p (by omega)).2.2.2 p (by omega) le_rfl
          rw [show p + 1 - 1 = p by omega]; linarith
    have h0 := htel k (by omega) le_rfl
    have hd0 : deltaSeq hn z 0 = 1 - rVal := by unfold deltaSeq; rw [XSeq_zero, ASeq_zero, mul_one]
    linarith
  refine ⟨k, hk2, hk_le_nm1, hmin, hre_pos, hkesc, hak_pos,
    fun j hjk => (hinv j (by omega)).2.1,
    fun j hj1 hjk => ((hinv j (by omega)).2.2.2 j hj1 le_rfl).2.1,
    fun j hjk => ⟨(hinv j (by omega)).1, hdel_mono j (k - 1) (by omega) (by omega)⟩,
    fun j hj1 hjk => ((hinv j (by omega)).2.2.2 j hj1 le_rfl).1,
    heta_sum, ⟨ht_pos, ht_lt⟩,
    fun j hj1 hjk => radial_R1_step hn z (hinv (j - 1) (by omega)).2.1 (hinv (j - 1) (by omega)).1
      (norm_N1_le hn z hz0 hS hj1 (by omega)),
    fun j hj1 hjk => radial_direct_step hn z (hinv (j - 1) (by omega)).2.1 (hinv (j - 1) (by omega)).1
      (norm_N1_le hn z hz0 hS hj1 (by omega))⟩

end EscapeProof

noncomputable def cHarm : ℕ → ℝ
  | 0 => 1
  | m + 1 => cHarm m * (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ))

lemma cHarm_succ (m : ℕ) : cHarm (m + 1) = cHarm m * (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) := rfl

lemma cHarm_pos : ∀ m, 0 < cHarm m
  | 0 => by simp [cHarm]
  | m + 1 => by rw [cHarm_succ]; exact mul_pos (cHarm_pos m) (by positivity)

lemma cHarm_ge_five_thirds {m : ℕ} (hm : 1 ≤ m) : (5 / 3 : ℝ) ≤ cHarm m := by
  induction m with
  | zero => omega
  | succ p ih =>
    cases p with
    | zero => rw [cHarm_succ]; simp only [cHarm]; norm_num
    | succ q =>
      have h1 := ih (by omega); rw [cHarm_succ]
      have h2 : (1 : ℝ) ≤ 1 + (2 / 3 : ℝ) / ((q + 2 : ℕ) : ℝ) := by
        have : (0 : ℝ) ≤ (2 / 3 : ℝ) / ((q + 2 : ℕ) : ℝ) := by positivity
        linarith
      nlinarith

lemma step_cube_bound (i : ℕ) (hi : 1 ≤ i) :
    (1 + (2 / 3 : ℝ) / (i : ℝ)) ^ 3 ≤
      (1 + 1 / (i : ℝ)) ^ 2 * (1 + 1 / (3 * (i : ℝ) ^ 2)) := by
  have hiR : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
  have h1 : (1 + 1 / (i : ℝ)) ^ 2 * (1 + 1 / (3 * (i : ℝ) ^ 2)) - (1 + (2 / 3 : ℝ) / (i : ℝ)) ^ 3 =
      (10 * (i : ℝ) + 9) / (27 * (i : ℝ) ^ 4) := by field_simp [hiR.ne']; ring
  have hpos : 0 ≤ (10 * (i : ℝ) + 9) / (27 * (i : ℝ) ^ 4) := by positivity
  linarith

lemma tail_telescope_step (i : ℕ) (hi : 3 ≤ i) :
    (1 - 1 / (2 * (i : ℝ))) * (1 + 1 / (3 * (i : ℝ) ^ 2)) ≤ 1 - 1 / (2 * ((i + 1 : ℕ) : ℝ)) := by
  have hiR : (3 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hi1 : (0 : ℝ) < (i : ℝ) + 1 := by linarith
  have hi0 : (0 : ℝ) < (i : ℝ) := by linarith
  push_cast
  have hdiff : (1 - 1 / (2 * ((i : ℝ) + 1))) - (1 - 1 / (2 * (i : ℝ))) * (1 + 1 / (3 * (i : ℝ) ^ 2)) =
      ((i : ℝ) ^ 2 - (i : ℝ) + 1) / (6 * (i : ℝ) ^ 3 * ((i : ℝ) + 1)) := by
    field_simp [hi0.ne', hi1.ne']; ring
  have hpos : 0 ≤ ((i : ℝ) ^ 2 - (i : ℝ) + 1) / (6 * (i : ℝ) ^ 3 * ((i : ℝ) + 1)) := by
    apply div_nonneg <;> nlinarith
  linarith

lemma tail_prod_bound (m : ℕ) (hm : 19 ≤ m) :
    ((cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2) / (1 - 1 / (2 * ((m + 1 : ℕ) : ℝ))) ≤
      ((cHarm 19) ^ 3 / (20 : ℝ) ^ 2) / (1 - 1 / (2 * (20 : ℝ))) := by
  induction m with
  | zero => omega
  | succ p ih =>
    by_cases hp : p < 19
    · rw [show p + 1 = 19 by omega]; norm_num
    · have hih := ih (by omega)
      have hp1_pos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
      have hp2_pos : (0 : ℝ) < ((p + 2 : ℕ) : ℝ) := by positivity
      have hratio : (cHarm (p + 1)) ^ 3 / ((p + 2 : ℕ) : ℝ) ^ 2 =
          ((cHarm p) ^ 3 / ((p + 1 : ℕ) : ℝ) ^ 2) *
            ((1 + (2 / 3 : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ 3 / (1 + 1 / ((p + 1 : ℕ) : ℝ)) ^ 2) := by
        rw [cHarm_succ]
        have h1p : (1 + 1 / ((p + 1 : ℕ) : ℝ)) = ((p + 2 : ℕ) : ℝ) / ((p + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hp1_pos.ne']; ring
        rw [h1p, mul_pow]; field_simp [hp1_pos.ne', hp2_pos.ne']
      have hsc := step_cube_bound (p + 1) (by omega)
      have hfac : (1 + (2 / 3 : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ 3 / (1 + 1 / ((p + 1 : ℕ) : ℝ)) ^ 2 ≤
          1 + 1 / (3 * ((p + 1 : ℕ) : ℝ) ^ 2) := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have htel := tail_telescope_step (p + 1) (by omega)
      have h1m_pos : (0 : ℝ) < 1 - 1 / (2 * ((p + 1 : ℕ) : ℝ)) := by
        have : (20 : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 20 ≤ p + 1)
        have : 1 / (2 * ((p + 1 : ℕ) : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have h2m_pos : (0 : ℝ) < 1 - 1 / (2 * ((p + 2 : ℕ) : ℝ)) := by
        have : (21 : ℝ) ≤ ((p + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ p + 2)
        have : 1 / (2 * ((p + 2 : ℕ) : ℝ)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        linarith
      have hdiv_step : (1 + 1 / (3 * ((p + 1 : ℕ) : ℝ) ^ 2)) / (1 - 1 / (2 * ((p + 2 : ℕ) : ℝ))) ≤
          1 / (1 - 1 / (2 * ((p + 1 : ℕ) : ℝ))) := by
        rw [div_le_div_iff₀ h2m_pos h1m_pos]; nlinarith [htel]
      have hbase_nn : 0 ≤ (cHarm p) ^ 3 / ((p + 1 : ℕ) : ℝ) ^ 2 :=
        div_nonneg (pow_nonneg (cHarm_pos p).le 3) (sq_nonneg _)
      have hstep : ((cHarm (p + 1)) ^ 3 / ((p + 2 : ℕ) : ℝ) ^ 2) / (1 - 1 / (2 * ((p + 2 : ℕ) : ℝ))) ≤
          ((cHarm p) ^ 3 / ((p + 1 : ℕ) : ℝ) ^ 2) / (1 - 1 / (2 * ((p + 1 : ℕ) : ℝ))) := by
        rw [hratio, mul_div_assoc]
        calc ((cHarm p) ^ 3 / ((p + 1 : ℕ) : ℝ) ^ 2) *
              (((1 + (2 / 3 : ℝ) / ((p + 1 : ℕ) : ℝ)) ^ 3 /
                (1 + 1 / ((p + 1 : ℕ) : ℝ)) ^ 2) / (1 - 1 / (2 * ((p + 2 : ℕ) : ℝ))))
            ≤ ((cHarm p) ^ 3 / ((p + 1 : ℕ) : ℝ) ^ 2) *
              ((1 + 1 / (3 * ((p + 1 : ℕ) : ℝ) ^ 2)) / (1 - 1 / (2 * ((p + 2 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hfac h2m_pos.le) hbase_nn
          _ ≤ ((cHarm p) ^ 3 / ((p + 1 : ℕ) : ℝ) ^ 2) * (1 / (1 - 1 / (2 * ((p + 1 : ℕ) : ℝ)))) :=
              mul_le_mul_of_nonneg_left hdiv_step hbase_nn
          _ = ((cHarm p) ^ 3 / ((p + 1 : ℕ) : ℝ) ^ 2) / (1 - 1 / (2 * ((p + 1 : ℕ) : ℝ))) := by ring
      exact le_trans hstep hih

lemma cHarm_ratio_mono (m : ℕ) :
    (cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (cHarm (m + 1)) ^ 3 / ((m + 2 : ℕ) : ℝ) ^ 2 := by
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hm2_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
  have h1p : (1 + 1 / ((m + 1 : ℕ) : ℝ)) = ((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    push_cast; field_simp [hm1_pos.ne']; ring
  have hdiff : (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 3 - (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ 2 =
      (9 * ((m + 1 : ℕ) : ℝ) + 8) / (27 * ((m + 1 : ℕ) : ℝ) ^ 3) := by field_simp [hm1_pos.ne']; ring
  have hge : (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ 2 ≤ (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 3 := by
    have hpos : 0 ≤ (9 * ((m + 1 : ℕ) : ℝ) + 8) / (27 * ((m + 1 : ℕ) : ℝ) ^ 3) := by positivity
    linarith
  have hfac : 1 ≤ (1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 3 / (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ 2 := by
    rw [one_le_div (by positivity)]; exact hge
  have hratio : (cHarm (m + 1)) ^ 3 / ((m + 2 : ℕ) : ℝ) ^ 2 =
      ((cHarm m) ^ 3 / ((m + 1 : ℕ) : ℝ) ^ 2) *
        ((1 + (2 / 3 : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ 3 / (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ 2) := by
    rw [cHarm_succ, h1p, mul_pow]; field_simp [hm1_pos.ne', hm2_pos.ne']
  rw [hratio]; nlinarith [div_nonneg (pow_nonneg (cHarm_pos m).le 3) (sq_nonneg ((m + 1 : ℕ) : ℝ))]

lemma cHarm_ratio_le_of_le {a b : ℕ} (hab : a ≤ b) :
    (cHarm a) ^ 3 / ((a + 1 : ℕ) : ℝ) ^ 2 ≤ (cHarm b) ^ 3 / ((b + 1 : ℕ) : ℝ) ^ 2 := by
  induction b with
  | zero => rw [show a = 0 by omega]
  | succ p ih =>
    by_cases hle : a ≤ p
    · exact le_trans (ih hle) (cHarm_ratio_mono p)
    · rw [show a = p + 1 by omega]

end C42a
