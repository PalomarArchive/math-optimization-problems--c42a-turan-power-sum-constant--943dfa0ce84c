module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Algebra.Polynomial.BigOperators


@[expose] public section

namespace C42a

open scoped BigOperators
open Polynomial

def powerSum {n : ℕ} (z : Fin n → ℂ) (k : ℕ) : ℂ :=
  ∑ i : Fin n, z i ^ k

noncomputable def maxPowerSum {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ) : ℝ :=
  (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩ (fun k => ‖powerSum z k‖)

noncomputable def turanR (n : ℕ) (hn : 1 ≤ n) : ℝ :=
  sInf {M : ℝ | ∃ z : Fin n → ℂ,
    (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z i‖) = 1) ∧
    M = maxPowerSum hn z}

noncomputable def turanC42 : ℝ :=
  Filter.limsup (fun n : ℕ => if h : 1 ≤ n then turanR n h else 0) Filter.atTop

lemma exists_normalized_tuple {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    (hmax : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i => ‖z i‖) = 1) :
    ∃ z' : Fin n → ℂ, z' ⟨0, hn⟩ = 1 ∧ (∀ i, ‖z' i‖ ≤ 1) ∧
      ∀ k, ‖powerSum z' k‖ = ‖powerSum z k‖ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖z i‖)
  have hnorm0 : ‖z i₀‖ = 1 := by linarith
  have hz0 : z i₀ ≠ 0 := fun h => by rw [h, norm_zero] at hnorm0; norm_num at hnorm0
  let σ : Fin n ≃ Fin n := Equiv.swap ⟨0, hn⟩ i₀
  refine ⟨fun i => z (σ i) / z i₀, ?_, ?_, ?_⟩
  · simp [σ, div_self hz0]
  · intro i
    rw [norm_div, hnorm0, div_one]
    have hle := Finset.le_sup' (fun j => ‖z j‖) (Finset.mem_univ (σ i))
    linarith
  · intro k
    unfold powerSum
    have hpow : ∀ i : Fin n, (z (σ i) / z i₀) ^ k = z (σ i) ^ k * ((z i₀) ^ k)⁻¹ :=
      fun i => by rw [div_pow, div_eq_mul_inv]
    simp_rw [hpow, ← Finset.sum_mul, ← div_eq_mul_inv]
    rw [Equiv.sum_comp σ (fun i => z i ^ k), norm_div, norm_pow, hnorm0, one_pow, div_one]

noncomputable def prodPoly {α : Type*} (T : Finset α) (w : α → ℂ) : ℂ[X] :=
  ∏ i ∈ T, (1 - C (w i) * X)

noncomputable def polyCoeff {α : Type*} (T : Finset α) (w : α → ℂ) (j : ℕ) : ℂ :=
  (prodPoly T w).coeff j

def subPowerSum {α : Type*} (T : Finset α) (w : α → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ T, (w i) ^ k

lemma polyCoeff_empty {α : Type*} (w : α → ℂ) (j : ℕ) :
    polyCoeff (∅ : Finset α) w j = if j = 0 then 1 else 0 := by
  simp only [polyCoeff, prodPoly, Finset.prod_empty, coeff_one]

lemma polyCoeff_zero {α : Type*} [DecidableEq α] (T : Finset α) (w : α → ℂ) :
    polyCoeff T w 0 = 1 := by
  induction T using Finset.induction_on with
  | empty => simp [polyCoeff_empty]
  | insert a s ha ih =>
    simp only [polyCoeff, prodPoly, Finset.prod_insert ha, sub_mul, one_mul, coeff_sub,
      mul_assoc, coeff_C_mul, coeff_X_mul_zero, mul_zero, sub_zero]
    exact ih

lemma polyCoeff_insert_succ {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) (w : α → ℂ) (j : ℕ) :
    polyCoeff (insert a s) w (j + 1) =
      polyCoeff s w (j + 1) - w a * polyCoeff s w j := by
  simp only [polyCoeff, prodPoly, Finset.prod_insert ha]
  rw [sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, coeff_X_mul]

lemma prodPoly_natDegree_le {α : Type*} [DecidableEq α] (T : Finset α) (w : α → ℂ) :
    (prodPoly T w).natDegree ≤ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [prodPoly]
  | insert a s ha ih =>
    rw [prodPoly, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have h1 : (1 - C (w a) * X : ℂ[X]).natDegree ≤ 1 := by
      calc (1 - C (w a) * X : ℂ[X]).natDegree
          ≤ max (1 : ℂ[X]).natDegree (C (w a) * X).natDegree := natDegree_sub_le _ _
        _ ≤ max 0 1 := max_le_max (by simp)
            (le_trans natDegree_mul_le (by simp))
        _ = 1 := by norm_num
    calc ((1 - C (w a) * X) * prodPoly s w).natDegree
        ≤ (1 - C (w a) * X).natDegree + (prodPoly s w).natDegree := natDegree_mul_le
      _ ≤ 1 + s.card := Nat.add_le_add h1 ih
      _ = s.card + 1 := Nat.add_comm _ _

lemma polyCoeff_eq_zero_of_card_lt {α : Type*} [DecidableEq α] (T : Finset α) (w : α → ℂ)
    {j : ℕ} (hj : T.card < j) : polyCoeff T w j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (prodPoly_natDegree_le T w) hj)

private lemma telescope_zeta_step (b : ℕ → ℂ) (ζ : ℂ) (m : ℕ) :
    b 0 * ζ ^ (m + 1) +
      ∑ j ∈ Finset.range m, (b (j + 1) - ζ * b j) * ζ ^ (m + 1 - (j + 1)) = b m * ζ := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc]
    have hsplit : b 0 * ζ ^ (k + 2) +
        ∑ j ∈ Finset.range k, (b (j + 1) - ζ * b j) * ζ ^ (k + 2 - (j + 1)) =
        (b 0 * ζ ^ (k + 1) +
          ∑ j ∈ Finset.range k, (b (j + 1) - ζ * b j) * ζ ^ (k + 1 - (j + 1))) * ζ := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j < k := Finset.mem_range.1 hj
        have hexp : k + 2 - (j + 1) = (k + 1 - (j + 1)) + 1 := by omega
        rw [hexp, pow_succ]; ring
    rw [hsplit, ih]
    have h1 : k + 1 + 1 - (k + 1) = 1 := by omega
    rw [h1, pow_one]; ring

theorem newton_identity_poly {α : Type*} [DecidableEq α] (T : Finset α) (w : α → ℂ) :
    ∀ l : ℕ, 1 ≤ l →
      -((l : ℂ) * polyCoeff T w l) =
        ∑ j ∈ Finset.range l, polyCoeff T w j * subPowerSum T w (l - j) := by
  induction T using Finset.induction_on with
  | empty =>
    intro l hl
    have hl0 : l ≠ 0 := by omega
    simp [polyCoeff_empty, hl0, subPowerSum]
  | insert a s ha ih =>
    intro l hl
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    set ζ := w a
    have hp : ∀ k, subPowerSum (insert a s) w k = ζ ^ k + subPowerSum s w k :=
      fun k => Finset.sum_insert ha
    simp_rw [hp, mul_add, Finset.sum_add_distrib]
    have hb0 : polyCoeff (insert a s) w 0 = polyCoeff s w 0 := by
      rw [polyCoeff_zero, polyCoeff_zero]
    have hI : ∑ j ∈ Finset.range (m + 1), polyCoeff (insert a s) w j * ζ ^ (m + 1 - j) =
        polyCoeff s w m * ζ := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, hb0]
      have hterm : ∀ j ∈ Finset.range m,
          polyCoeff (insert a s) w (j + 1) * ζ ^ (m + 1 - (j + 1)) =
            (polyCoeff s w (j + 1) - ζ * polyCoeff s w j) * ζ ^ (m + 1 - (j + 1)) :=
        fun j _ => by rw [polyCoeff_insert_succ ha]
      rw [Finset.sum_congr rfl hterm, add_comm]
      exact telescope_zeta_step (polyCoeff s w) ζ m
    have hII : ∑ j ∈ Finset.range (m + 1), polyCoeff (insert a s) w j * subPowerSum s w (m + 1 - j) =
        -(((m + 1 : ℕ) : ℂ) * polyCoeff s w (m + 1)) + ζ * ((m : ℂ) * polyCoeff s w m) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, hb0]
      have hterm : ∀ j ∈ Finset.range m,
          polyCoeff (insert a s) w (j + 1) * subPowerSum s w (m + 1 - (j + 1)) =
            polyCoeff s w (j + 1) * subPowerSum s w (m + 1 - (j + 1)) -
              ζ * (polyCoeff s w j * subPowerSum s w (m - j)) := by
        intro j _
        rw [polyCoeff_insert_succ ha, Nat.add_sub_add_right]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hfull : (∑ j ∈ Finset.range m, polyCoeff s w (j + 1) * subPowerSum s w (m + 1 - (j + 1))) +
          polyCoeff s w 0 * subPowerSum s w (m + 1) =
          ∑ j ∈ Finset.range (m + 1), polyCoeff s w j * subPowerSum s w (m + 1 - j) := by
        rw [Finset.sum_range_succ']; simp only [Nat.sub_zero]
      have hfull_eq : ∑ j ∈ Finset.range (m + 1), polyCoeff s w j * subPowerSum s w (m + 1 - j) =
          -(((m + 1 : ℕ) : ℂ) * polyCoeff s w (m + 1)) := (ih (m + 1) (by omega)).symm
      have hsub_eq : ∑ j ∈ Finset.range m, polyCoeff s w j * subPowerSum s w (m - j) =
          -((m : ℂ) * polyCoeff s w m) := by
        cases m with
        | zero => simp
        | succ k => exact (ih (k + 1) (by omega)).symm
      rw [hsub_eq]
      linear_combination hfull + hfull_eq
    rw [hI, hII, polyCoeff_insert_succ ha]
    push_cast; ring

section BiroIdentities

variable {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)

noncomputable def bSeq (j : ℕ) : ℂ :=
  polyCoeff (Finset.univ.erase ⟨0, hn⟩) z j

noncomputable def CSeq (j : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (j + 1), bSeq hn z i

noncomputable def USeq (l : ℕ) : ℂ :=
  ∑ j ∈ Finset.range l, CSeq hn z j

lemma bSeq_zero : bSeq hn z 0 = 1 :=
  polyCoeff_zero _ _

lemma bSeq_n : bSeq hn z n = 0 := by
  apply polyCoeff_eq_zero_of_card_lt
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega

lemma CSeq_zero : CSeq hn z 0 = 1 := by
  simp [CSeq, bSeq_zero]

lemma CSeq_succ (j : ℕ) : CSeq hn z (j + 1) = CSeq hn z j + bSeq hn z (j + 1) := by
  simp [CSeq, Finset.sum_range_succ]

theorem biro_N1 (hz0 : z ⟨0, hn⟩ = 1) (l : ℕ) (hl : 1 ≤ l) :
    CSeq hn z (l - 1) - (l : ℂ) * bSeq hn z l =
      ∑ j ∈ Finset.range l, bSeq hn z j * powerSum z (l - j) := by
  have hS : ∀ k : ℕ, powerSum z k = 1 + subPowerSum (Finset.univ.erase ⟨0, hn⟩) z k := fun k => by
    unfold powerSum subPowerSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩), hz0, one_pow]
  simp_rw [hS, mul_add, mul_one, Finset.sum_add_distrib]
  have hN := newton_identity_poly (Finset.univ.erase ⟨0, hn⟩) z l hl
  have hC : ∑ j ∈ Finset.range l, bSeq hn z j = CSeq hn z (l - 1) := by
    unfold CSeq; rw [show l - 1 + 1 = l by omega]
  rw [hC]
  change CSeq hn z (l - 1) - (l : ℂ) * polyCoeff (Finset.univ.erase ⟨0, hn⟩) z l =
    CSeq hn z (l - 1) +
      ∑ j ∈ Finset.range l, polyCoeff (Finset.univ.erase ⟨0, hn⟩) z j *
        subPowerSum (Finset.univ.erase ⟨0, hn⟩) z (l - j)
  rw [← hN]; ring

private lemma abel_sum_idx_bSeq :
    ∀ N : ℕ, ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) * bSeq hn z (k + 1) =
      (N : ℂ) * CSeq hn z N - USeq hn z N
  | 0 => by simp [USeq]
  | r + 1 => by
    rw [Finset.sum_range_succ, abel_sum_idx_bSeq r]
    unfold USeq; rw [Finset.sum_range_succ, CSeq_succ]; push_cast; ring

private lemma double_sum_bSeq_to_CSeq (hz0 : z ⟨0, hn⟩ = 1) :
    ∀ L : ℕ, ∑ k ∈ Finset.range L, ∑ j ∈ Finset.range (k + 1), bSeq hn z j * powerSum z (k + 1 - j) =
      ∑ j ∈ Finset.range L, CSeq hn z j * powerSum z (L - j)
  | 0 => by simp
  | r + 1 => by
    rw [Finset.sum_range_succ, double_sum_bSeq_to_CSeq hz0 r]
    rw [Finset.sum_range_succ' (f := fun j => CSeq hn z j * powerSum z (r + 1 - j)),
        Finset.sum_range_succ' (f := fun j => bSeq hn z j * powerSum z (r + 1 - j))]
    simp only [Nat.sub_zero, Nat.add_sub_add_right, CSeq_zero, bSeq_zero]
    rw [← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [CSeq_succ]; ring

theorem biro_N2 (hz0 : z ⟨0, hn⟩ = 1) (l : ℕ) :
    2 * USeq hn z l - (l : ℂ) * CSeq hn z l =
      ∑ j ∈ Finset.range l, CSeq hn z j * powerSum z (l - j) := by
  cases l with
  | zero => simp [USeq]
  | succ m =>
    set L := m + 1
    have hsumN1 : ∑ k ∈ Finset.range L, (CSeq hn z k - ((k + 1 : ℕ) : ℂ) * bSeq hn z (k + 1)) =
        ∑ k ∈ Finset.range L, ∑ j ∈ Finset.range (k + 1), bSeq hn z j * powerSum z (k + 1 - j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simpa only [Nat.add_sub_cancel] using biro_N1 hn z hz0 (k + 1) (by omega)
    have hLHS : ∑ k ∈ Finset.range L, (CSeq hn z k - ((k + 1 : ℕ) : ℂ) * bSeq hn z (k + 1)) =
        2 * USeq hn z L - (L : ℂ) * CSeq hn z L := by
      rw [Finset.sum_sub_distrib]
      have hU : ∑ k ∈ Finset.range L, CSeq hn z k = USeq hn z L := rfl
      rw [hU, abel_sum_idx_bSeq hn z L]; ring
    rw [← hLHS, hsumN1, double_sum_bSeq_to_CSeq hn z hz0 L]

end BiroIdentities

end C42a
