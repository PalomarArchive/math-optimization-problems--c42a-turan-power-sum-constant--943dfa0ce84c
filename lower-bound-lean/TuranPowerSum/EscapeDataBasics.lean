module

public import TuranPowerSum.HarmonicAndIHi


@[expose] public section

namespace C42a

open scoped BigOperators

lemma weighted_cauchy_schwarz_sq {ι : Type*} (S : Finset ι) (w f g : ι → ℝ)
    (hw : ∀ j ∈ S, 0 < w j) :
    (∑ j ∈ S, f j * g j) ^ 2 ≤
      (∑ j ∈ S, w j * f j ^ 2) * (∑ j ∈ S, g j ^ 2 / w j) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun j => Real.sqrt (w j) * f j) (fun j => g j / Real.sqrt (w j))
  have h1 : ∑ j ∈ S, (Real.sqrt (w j) * f j) * (g j / Real.sqrt (w j)) = ∑ j ∈ S, f j * g j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hsq : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.2 (hw j hj)).ne'
    field_simp [hsq]
  have h2 : ∑ j ∈ S, (Real.sqrt (w j) * f j) ^ 2 = ∑ j ∈ S, w j * f j ^ 2 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_pow, Real.sq_sqrt (hw j hj).le]
  have h3 : ∑ j ∈ S, (g j / Real.sqrt (w j)) ^ 2 = ∑ j ∈ S, g j ^ 2 / w j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [div_pow, Real.sq_sqrt (hw j hj).le]
  rw [h1, h2, h3] at hcs; exact hcs

lemma sum_range_id_real (k : ℕ) :
    2 * ∑ j ∈ Finset.range k, (j : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_range_sq_real (k : ℕ) :
    6 * ∑ j ∈ Finset.range k, (j : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) - 1) * (2 * (k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma sum_Ico_shift_sq_le {k : ℕ} (hk1 : 1 ≤ k) (cSh : ℝ) :
    ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) - cSh * (k : ℝ)) ^ 2 ≤
      (k : ℝ) ^ 3 * (1 / 3 - cSh + cSh ^ 2) := by
  have hsplit : ∑ j ∈ Finset.range k, ((j : ℝ) - cSh * (k : ℝ)) ^ 2 =
      ((0 : ℝ) - cSh * (k : ℝ)) ^ 2 + ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) - cSh * (k : ℝ)) ^ 2 := by
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Ico 1 k) := by simp
    have hunion : ({0} : Finset ℕ) ∪ Finset.Ico 1 k = Finset.range k := by
      ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico, Finset.mem_range]; omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]; simp
  have hexp : ∑ j ∈ Finset.range k, ((j : ℝ) - cSh * (k : ℝ)) ^ 2 =
      (∑ j ∈ Finset.range k, (j : ℝ) ^ 2) - 2 * cSh * (k : ℝ) * (∑ j ∈ Finset.range k, (j : ℝ)) +
        (k : ℝ) * (cSh * (k : ℝ)) ^ 2 := by
    calc ∑ j ∈ Finset.range k, ((j : ℝ) - cSh * (k : ℝ)) ^ 2
        = ∑ j ∈ Finset.range k, ((j : ℝ) ^ 2 - 2 * cSh * (k : ℝ) * (j : ℝ) + (cSh * (k : ℝ)) ^ 2) :=
          Finset.sum_congr rfl fun j _ => by ring
      _ = (∑ j ∈ Finset.range k, (j : ℝ) ^ 2) -
            (∑ j ∈ Finset.range k, 2 * cSh * (k : ℝ) * (j : ℝ)) +
            (∑ j ∈ Finset.range k, (cSh * (k : ℝ)) ^ 2) := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (∑ j ∈ Finset.range k, (j : ℝ) ^ 2) - 2 * cSh * (k : ℝ) * (∑ j ∈ Finset.range k, (j : ℝ)) +
            (k : ℝ) * (cSh * (k : ℝ)) ^ 2 := by rw [← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := sum_range_id_real k
  have h2 := sum_range_sq_real k
  have hclosed : ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) - cSh * (k : ℝ)) ^ 2 =
      (k : ℝ) ^ 3 * (1 / 3 - cSh + cSh ^ 2) + (k : ℝ) ^ 2 * (-(1 / 2 : ℝ) + cSh - cSh ^ 2) + (k : ℝ) / 6 := by
    linear_combination -hsplit + hexp + (1 / 6 : ℝ) * h2 - cSh * (k : ℝ) * h1
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hquad : -(1 / 2 : ℝ) + cSh - cSh ^ 2 ≤ -(1 / 4 : ℝ) := by nlinarith [sq_nonneg (cSh - 1 / 2)]
  have hrem : (k : ℝ) ^ 2 * (-(1 / 2 : ℝ) + cSh - cSh ^ 2) + (k : ℝ) / 6 ≤ 0 := by
    have := mul_le_mul_of_nonneg_left hquad (sq_nonneg (k : ℝ)); nlinarith
  linarith

structure EscapeData {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) where
  hz0 : z ⟨0, hn⟩ = 1
  hS : ∀ l ∈ Finset.Icc 1 n, ‖powerSum z l‖ ≤ qVal
  k : ℕ
  hk2 : 2 ≤ k
  hk_le : k ≤ n - 1
  hmin : ∀ i, 1 ≤ i → i < k →
    rVal * aSeq hn z i * XSeq hn z (i - 1) ≤ (bSeq hn z i * star (CSeq hn z (i - 1))).re
  hre_pos : 0 < (bSeq hn z k * star (CSeq hn z (k - 1))).re
  hkesc : (bSeq hn z k * star (CSeq hn z (k - 1))).re < rVal * aSeq hn z k * XSeq hn z (k - 1)
  hak_pos : 0 < aSeq hn z k
  hXpos : ∀ j < k, 0 < XSeq hn z j
  hXmono : ∀ j, 1 ≤ j → j < k → XSeq hn z (j - 1) ≤ XSeq hn z j
  hdel : ∀ j < k, 1 - rVal ≤ deltaSeq hn z j ∧ deltaSeq hn z j ≤ deltaSeq hn z (k - 1)
  heta_nn : ∀ j, 1 ≤ j → j < k → 0 ≤ etaSeq hn z j
  heta_sum : 1 - rVal + ∑ j ∈ Finset.Ico 1 k, etaSeq hn z j ≤ deltaSeq hn z (k - 1)
  ht_bounds : 0 < XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal ∧
    XSeq hn z (k - 1) / ASeq hn z (k - 1) - rVal < (qVal - 1 / 2) / rVal
  hR1 : ∀ j, 1 ≤ j → j < k →
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 / XSeq hn z (j - 1) ≤
      2 * xiVal * XSeq hn z (j - 1) - 2 * qVal ^ 2 * (1 + rVal) * deltaSeq hn z (j - 1) +
        2 * (j : ℝ) * etaSeq hn z j
  hRad : ∀ j, 1 ≤ j → j < k →
    ((j : ℝ) * aSeq hn z j - rVal * XSeq hn z (j - 1)) ^ 2 ≤
      xiVal * ASeq hn z (j - 1) ^ 2 + 2 * XSeq hn z (j - 1) * (j : ℝ) * etaSeq hn z j

namespace EscapeData

variable {n : ℕ} {hn : 1 ≤ n} {z : Fin n → ℂ} (E : EscapeData hn z)

noncomputable def A : ℝ := ASeq hn z (E.k - 1)
noncomputable def X : ℝ := XSeq hn z (E.k - 1)
noncomputable def s : ℝ := E.X / E.A
noncomputable def t : ℝ := E.s - rVal
noncomputable def V : ℝ := VSeq hn z E.k
noncomputable def Vm : ℝ := ∑ j ∈ Finset.Ico 1 E.k, XSeq hn z (j - 1)
noncomputable def W : ℝ := ∑ j ∈ Finset.range E.k, ASeq hn z j
noncomputable def M : ℝ := ∑ j ∈ Finset.range E.k, (j : ℝ) * aSeq hn z j
noncomputable def M2 : ℝ := ∑ j ∈ Finset.range E.k, (j : ℝ) ^ 2 * aSeq hn z j
noncomputable def v : ℝ := E.V / ((E.k : ℝ) * E.A)
noncomputable def vm : ℝ := E.Vm / ((E.k : ℝ) * E.A)
noncomputable def th : ℝ := (E.V - rVal * E.W) / ((E.k : ℝ) * E.t * E.A)
noncomputable def mNorm : ℝ := E.M / ((E.k : ℝ) * E.A)
noncomputable def gam : ℝ := E.mNorm / E.v
noncomputable def gamM : ℝ := E.mNorm / E.vm
noncomputable def Q0 : ℝ :=
  2 * xiVal * E.vm + 2 * (1 - 1 / (E.k : ℝ)) * E.t -
    2 * qVal ^ 2 * (1 + rVal) * max 0 (E.th - 1 / (E.k : ℝ)) * E.t
noncomputable def remNum : ℝ := E.Q0 - (E.gamM - rVal) ^ 2 * E.vm
noncomputable def remVar : ℝ := E.remNum / E.v

lemma kR_pos : (0 : ℝ) < (E.k : ℝ) := by exact_mod_cast (by have := E.hk2; omega : 0 < E.k)
lemma A_pos : 0 < E.A := ASeq_pos hn z (E.k - 1)
lemma X_pos : 0 < E.X := E.hXpos (E.k - 1) (by have := E.hk2; omega)
lemma kA_pos : 0 < (E.k : ℝ) * E.A := mul_pos E.kR_pos E.A_pos
lemma t_pos : 0 < E.t := E.ht_bounds.1
lemma t_lt : E.t < (qVal - 1 / 2) / rVal := E.ht_bounds.2
lemma s_eq : E.s = rVal + E.t := by unfold t; ring
lemma s_pos : 0 < E.s := div_pos E.X_pos E.A_pos
lemma X_eq_sA : E.X = E.s * E.A := by unfold s; exact (div_mul_cancel₀ E.X E.A_pos.ne').symm

lemma tA_eq : E.t * E.A = deltaSeq hn z (E.k - 1) := by
  unfold t s deltaSeq; rw [sub_mul, div_mul_cancel₀ E.X E.A_pos.ne']; rfl

lemma X_le_sA {j : ℕ} (hjk : j < E.k) : XSeq hn z j ≤ E.s * E.A := by
  rw [← E.X_eq_sA]
  have hmono : ∀ a b, a ≤ b → b < E.k → XSeq hn z a ≤ XSeq hn z b := by
    intro a b hab hbk; induction b with
    | zero => rw [show a = 0 by omega]
    | succ p ih =>
      by_cases hle : a ≤ p
      · exact le_trans (ih hle (by omega)) (by simpa using E.hXmono (p + 1) (by omega) hbk)
      · rw [show a = p + 1 by omega]
  exact hmono j (E.k - 1) (by omega) (by have := E.hk2; omega)

lemma Vm_eq_sum_range : E.Vm = ∑ i ∈ Finset.range (E.k - 1), XSeq hn z i := by
  unfold Vm
  refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
  · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
  · intro i hi; simp only [Finset.mem_range] at hi; exact ⟨i + 1, Finset.mem_Ico.2 ⟨by omega, by omega⟩, by omega⟩
  · intro j _; rfl

lemma Vm_eq : E.Vm = E.V - E.X := by
  rw [E.Vm_eq_sum_range]; unfold V VSeq X
  have hk : E.k = (E.k - 1) + 1 := by have := E.hk2; omega
  conv_rhs => rw [hk, Finset.sum_range_succ, ← hk]; ring

lemma Vm_pos : 0 < E.Vm := by
  rw [E.Vm_eq_sum_range]
  have h0 : 0 ∈ Finset.range (E.k - 1) := Finset.mem_range.2 (by have := E.hk2; omega)
  have hge := Finset.single_le_sum (fun i _ => XSeq_nonneg hn z i) h0
  rw [XSeq_zero] at hge; linarith

lemma V_pos : 0 < E.V := by have h1 := E.Vm_eq; linarith [E.Vm_pos, E.X_pos]
lemma v_pos : 0 < E.v := div_pos E.V_pos E.kA_pos
lemma vm_pos : 0 < E.vm := div_pos E.Vm_pos E.kA_pos

lemma vm_eq : E.vm = E.v - E.s / (E.k : ℝ) := by
  unfold vm v; rw [E.Vm_eq, E.X_eq_sA, sub_div]; congr 1
  field_simp [E.A_pos.ne', E.kR_pos.ne']

lemma v_le_s : E.v ≤ E.s := by
  unfold v; rw [div_le_iff₀ E.kA_pos]
  calc E.V = ∑ j ∈ Finset.range E.k, XSeq hn z j := rfl
    _ ≤ ∑ _j ∈ Finset.range E.k, E.s * E.A := Finset.sum_le_sum fun j hj => E.X_le_sA (Finset.mem_range.1 hj)
    _ = E.s * ((E.k : ℝ) * E.A) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

lemma vm_le_v : E.vm ≤ E.v := by
  rw [E.vm_eq]; have : 0 ≤ E.s / (E.k : ℝ) := div_nonneg E.s_pos.le E.kR_pos.le; linarith

lemma W_add_M : E.W + E.M = (E.k : ℝ) * E.A := by
  have hgen : ∀ m, 1 ≤ m →
      (∑ j ∈ Finset.range m, ASeq hn z j) + (∑ j ∈ Finset.range m, (j : ℝ) * aSeq hn z j) =
        (m : ℝ) * ASeq hn z (m - 1) := by
    intro m hm1; induction m with
    | zero => omega
    | succ p ih =>
      cases p with
      | zero => simp [ASeq_zero]
      | succ q =>
        have h1 := ih (by omega); simp only [Nat.add_sub_cancel] at h1 ⊢
        rw [Finset.sum_range_succ (f := fun j => ASeq hn z j),
            Finset.sum_range_succ (f := fun j => (j : ℝ) * aSeq hn z j)]
        have hAs := ASeq_succ hn z q; push_cast at h1 ⊢; linear_combination h1 - ((q : ℝ) + 1) * hAs
  exact hgen E.k (by have := E.hk2; omega)

lemma V_sub_rW_eq : E.V - rVal * E.W = ∑ j ∈ Finset.range E.k, deltaSeq hn z j := by
  unfold V VSeq W deltaSeq; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]

lemma V_sub_rW_eq_th : E.V - rVal * E.W = (E.k : ℝ) * E.t * E.A * E.th := by
  unfold th; exact (mul_div_cancel₀ _ (mul_pos (mul_pos E.kR_pos E.t_pos) E.A_pos).ne').symm

lemma th_mem : 0 ≤ E.th ∧ E.th ≤ 1 := by
  unfold th; have hden : 0 < (E.k : ℝ) * E.t * E.A := mul_pos (mul_pos E.kR_pos E.t_pos) E.A_pos
  rw [E.V_sub_rW_eq]
  constructor
  · apply div_nonneg _ hden.le; apply Finset.sum_nonneg; intro j hj
    linarith [(E.hdel j (Finset.mem_range.1 hj)).1, rVal_lt_one]
  · rw [div_le_one hden]
    calc ∑ j ∈ Finset.range E.k, deltaSeq hn z j
        ≤ ∑ _j ∈ Finset.range E.k, E.t * E.A := Finset.sum_le_sum fun j hj => by
          rw [E.tA_eq]; exact (E.hdel j (Finset.mem_range.1 hj)).2
      _ = (E.k : ℝ) * E.t * E.A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

include E in
lemma a1_pos : 0 < aSeq hn z 1 := by
  have h1 := norm_N1_le hn z E.hz0 E.hS (l := 1) le_rfl (by have := E.hk2; have := E.hk_le; omega)
  simp only [Nat.sub_self, CSeq_zero, ASeq_zero, mul_one, Nat.cast_one, one_mul] at h1
  have htri : 1 - aSeq hn z 1 ≤ ‖(1 : ℂ) - bSeq hn z 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (bSeq hn z 1); rwa [norm_one] at this
  have hq1 : qVal < 1 := lt_trans qVal_lt_rVal rVal_lt_one; linarith

lemma M_pos : 0 < E.M := by
  unfold M
  have h1 : 1 ∈ Finset.range E.k := Finset.mem_range.2 (by have := E.hk2; omega)
  have hge := Finset.single_le_sum (f := fun (j : ℕ) => (j : ℝ) * aSeq hn z j)
    (fun j _ => mul_nonneg (Nat.cast_nonneg j) (aSeq_nonneg hn z j)) h1
  simp only [Nat.cast_one, one_mul] at hge; linarith [E.a1_pos]

lemma mNorm_pos : 0 < E.mNorm := div_pos E.M_pos E.kA_pos
lemma gam_pos : 0 < E.gam := div_pos E.mNorm_pos E.v_pos
lemma gamM_pos : 0 < E.gamM := div_pos E.mNorm_pos E.vm_pos
lemma gam_mul_v : E.gam * E.v = E.mNorm := div_mul_cancel₀ _ E.v_pos.ne'
lemma gamM_mul_vm : E.gamM * E.vm = E.mNorm := div_mul_cancel₀ _ E.vm_pos.ne'

lemma W_div_kA_eq : E.W / ((E.k : ℝ) * E.A) = (E.v - E.th * E.t) / rVal := by
  have h1 := E.V_sub_rW_eq_th
  have hV : E.V = (E.k : ℝ) * E.A * E.v := by unfold v; exact (mul_div_cancel₀ _ E.kA_pos.ne').symm
  rw [div_eq_div_iff E.kA_pos.ne' rVal_pos.ne']; linarith

lemma mNorm_eq : E.mNorm = 1 - E.v / rVal + E.th * E.t / rVal := by
  have hWM := E.W_add_M
  have h1 : E.mNorm = 1 - E.W / ((E.k : ℝ) * E.A) := by
    unfold mNorm; rw [eq_sub_iff_add_eq, ← add_div, add_comm, hWM, div_self E.kA_pos.ne']
  rw [h1, E.W_div_kA_eq]; ring

end EscapeData

end C42a
