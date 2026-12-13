module

public import Mathlib.Analysis.Real.Sqrt


@[expose] public section

namespace C42a

def SC : Int := 1000000000000

abbrev SReal : ℝ := (SC : ℝ)

lemma SReal_pos : (0 : ℝ) < SReal := by
  unfold SReal SC; norm_num

structure Iv where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Iv.Mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / SReal ≤ x ∧ x ≤ (I.hi : ℝ) / SReal

def forceInt {α : Type} (n : Int) (k : Int → α) : α :=
  match n with
  | Int.ofNat m => k (Int.ofNat m)
  | Int.negSucc m => k (Int.negSucc m)

def forceIv {α : Type} (x : Iv) (k : Iv → α) : α :=
  match x.lo, x.hi with
  | Int.ofNat a, Int.ofNat b => k ⟨Int.ofNat a, Int.ofNat b⟩
  | Int.ofNat a, Int.negSucc b => k ⟨Int.ofNat a, Int.negSucc b⟩
  | Int.negSucc a, Int.ofNat b => k ⟨Int.negSucc a, Int.ofNat b⟩
  | Int.negSucc a, Int.negSucc b => k ⟨Int.negSucc a, Int.negSucc b⟩

lemma forceInt_eq {α : Type} (n : Int) (k : Int → α) : forceInt n k = k n := by
  cases n <;> rfl

lemma forceIv_eq {α : Type} (x : Iv) (k : Iv → α) : forceIv x k = k x := by
  cases x with
  | mk a b => cases a <;> cases b <;> rfl

lemma forceIv_id {α : Type} (x : Iv) (k : Iv → α) : forceIv x k = k x :=
  forceIv_eq x k

def floorDiv (a b : Int) : Int := a.ediv b

def ceilDiv (a b : Int) : Int := -((-a).ediv b)

def ivConst (num den : Int) : Iv :=
  ⟨floorDiv (num * SC) den, ceilDiv (num * SC) den⟩

def ivPt (x : Int) : Iv := ⟨x, x⟩

def ivAdd (a b : Iv) : Iv := ⟨a.lo + b.lo, a.hi + b.hi⟩
def ivSub (a b : Iv) : Iv := ⟨a.lo - b.hi, a.hi - b.lo⟩
def ivNeg (a : Iv) : Iv := ⟨-a.hi, -a.lo⟩

def min4 (a b c d : Int) : Int := min (min a b) (min c d)
def max4 (a b c d : Int) : Int := max (max a b) (max c d)

def ivMul (a b : Iv) : Iv :=
  let p1 := a.lo * b.lo
  let p2 := a.lo * b.hi
  let p3 := a.hi * b.lo
  let p4 := a.hi * b.hi
  ⟨floorDiv (min4 p1 p2 p3 p4) SC, ceilDiv (max4 p1 p2 p3 p4) SC⟩

def ivSq (a : Iv) : Iv :=
  if 0 ≤ a.lo then
    ⟨floorDiv (a.lo * a.lo) SC, ceilDiv (a.hi * a.hi) SC⟩
  else if a.hi ≤ 0 then
    ⟨floorDiv (a.hi * a.hi) SC, ceilDiv (a.lo * a.lo) SC⟩
  else
    let m := max (-a.lo) a.hi
    ⟨0, ceilDiv (m * m) SC⟩

def ivDivPos (a b : Iv) : Iv :=
  let lo := if 0 ≤ a.lo then floorDiv (a.lo * SC) b.hi else floorDiv (a.lo * SC) b.lo
  let hi := if 0 ≤ a.hi then ceilDiv (a.hi * SC) b.lo else ceilDiv (a.hi * SC) b.hi
  ⟨lo, hi⟩

def newtonStep (m x : Nat) : Nat :=
  if x == 0 then 0 else (x + m / x) / 2

def newtonIter : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, m, x =>
    let y := newtonStep m x
    if y < x then newtonIter fuel m y else x

def isqrtInit (m : Nat) : Nat :=
  if m < 100 then 10
  else if m < 10000 then 100
  else if m < 1000000 then 1000
  else if m < 100000000 then 10000
  else if m < 10000000000 then 100000
  else if m < 1000000000000 then 1000000
  else if m < 100000000000000 then 10000000
  else if m < 10000000000000000 then 100000000
  else if m < 1000000000000000000 then 1000000000
  else if m < 100000000000000000000 then 10000000000
  else if m < 10000000000000000000000 then 100000000000
  else if m < 1000000000000000000000000 then 1000000000000
  else if m < 100000000000000000000000000 then 10000000000000
  else if m < 10000000000000000000000000000 then 100000000000000
  else m

def isqrtFloor (n : Int) : Int :=
  if 0 < n then
    let m := n.toNat
    let r := newtonIter 12 m (isqrtInit m)
    if r * r ≤ m then Int.ofNat r else 0
  else 0

def isqrtCeil (n : Int) : Int :=
  if 0 < n then
    let m := n.toNat
    let r := newtonIter 12 m (isqrtInit m)
    if m ≤ r * r then Int.ofNat r
    else if m ≤ (r + 1) * (r + 1) then Int.ofNat (r + 1)
    else Int.ofNat (m + 1)
  else 0

def ivSqrtLo (a : Iv) : Int :=
  if 0 < a.lo then isqrtFloor (a.lo * SC) else 0

def ivSqrtHi (a : Iv) : Int :=
  if 0 < a.hi then isqrtCeil (a.hi * SC) else 0

def ivSqrtNN (a : Iv) : Iv := ⟨ivSqrtLo a, ivSqrtHi a⟩
def ivClampNN (a : Iv) : Iv := ⟨max 0 a.lo, max 0 a.hi⟩

def ivDyadic (idx shift : Nat) : Iv :=
  let den : Int := Int.ofNat (2 ^ shift)
  ⟨floorDiv (Int.ofNat idx * SC) den, ceilDiv (Int.ofNat (idx + 1) * SC) den⟩

lemma floorDiv_mul_le (a b : Int) (hb : 0 < b) : floorDiv a b * b ≤ a := by
  unfold floorDiv
  have h1 : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have h2 : 0 ≤ a % b := Int.emod_nonneg a (ne_of_gt hb)
  change (a / b) * b ≤ a
  have h4 : (a / b) * b = b * (a / b) := Int.mul_comm _ _
  omega

lemma le_ceilDiv_mul (a b : Int) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h1 : b * ((-a) / b) + (-a) % b = -a := Int.mul_ediv_add_emod (-a) b
  have h2 : 0 ≤ (-a) % b := Int.emod_nonneg (-a) (ne_of_gt hb)
  change a ≤ -((-a) / b) * b
  have h4 : (-a) / b * b = b * ((-a) / b) := Int.mul_comm _ _
  have h5 : -((-a) / b) * b = -((-a) / b * b) := by ring
  omega

lemma floorDiv_le_div (a b : Int) (hb : 0 < b) :
    (floorDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast floorDiv_mul_le a b hb

lemma div_le_ceilDiv (a b : Int) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast le_ceilDiv_mul a b hb

lemma ivConst_mem (num den : Int) (hd : 0 < den) :
    (ivConst num den).Mem ((num : ℝ) / (den : ℝ)) := by
  have hS : (0 : ℝ) < SReal := SReal_pos
  constructor
  · rw [div_le_iff₀ hS, div_mul_eq_mul_div]
    have h1 := floorDiv_le_div (num * SC) den hd
    push_cast at h1; exact h1
  · rw [le_div_iff₀ hS, div_mul_eq_mul_div]
    have h1 := div_le_ceilDiv (num * SC) den hd
    push_cast at h1; exact h1

lemma ivPt_mem (k : Int) : (ivPt k).Mem ((k : ℝ) / SReal) := ⟨le_rfl, le_rfl⟩

lemma Iv.Mem.mono {I : Iv} {x : ℝ} (h : I.Mem x) {lo' hi' : Int}
    (hlo : lo' ≤ I.lo) (hhi : I.hi ≤ hi') : (⟨lo', hi'⟩ : Iv).Mem x :=
  ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hlo) SReal_pos.le) h.1,
   le_trans h.2 (div_le_div_of_nonneg_right (by exact_mod_cast hhi) SReal_pos.le)⟩

lemma ivAdd_mem {a b : Iv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivAdd a b).Mem (x + y) := by
  constructor
  · simp only [ivAdd, Int.cast_add]; rw [add_div]; linarith [hx.1, hy.1]
  · simp only [ivAdd, Int.cast_add]; rw [add_div]; linarith [hx.2, hy.2]

lemma ivSub_mem {a b : Iv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivSub a b).Mem (x - y) := by
  constructor
  · simp only [ivSub, Int.cast_sub]; rw [sub_div]; linarith [hx.1, hy.2]
  · simp only [ivSub, Int.cast_sub]; rw [sub_div]; linarith [hx.2, hy.1]

lemma ivNeg_mem {a : Iv} {x : ℝ} (hx : a.Mem x) :
    (ivNeg a).Mem (-x) := by
  constructor <;> (simp only [ivNeg, Int.cast_neg, neg_div]; linarith [hx.1, hx.2])

private lemma mul_mem_endpoints {a1 a2 x : ℝ} (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (y : ℝ) :
    min (a1 * y) (a2 * y) ≤ x * y ∧ x * y ≤ max (a1 * y) (a2 * y) := by
  by_cases hy : 0 ≤ y
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx1 hy),
           le_trans (mul_le_mul_of_nonneg_right hx2 hy) (le_max_right _ _)⟩
  · push Not at hy
    exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx2 hy.le),
           le_trans (mul_le_mul_of_nonpos_right hx1 hy.le) (le_max_left _ _)⟩

private lemma prod_bounds_four {a1 a2 b1 b2 x y : ℝ}
    (hx1 : a1 ≤ x) (hx2 : x ≤ a2) (hy1 : b1 ≤ y) (hy2 : y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hb1 := mul_mem_endpoints hx1 hx2 b1
  have hb2 := mul_mem_endpoints hx1 hx2 b2
  have hxy := mul_mem_endpoints hy1 hy2 x
  rw [mul_comm b1 x] at hxy; rw [mul_comm b2 x] at hxy; rw [mul_comm y x] at hxy
  have hm1 : min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ min (a1 * b1) (a2 * b1) :=
    min_le_min (min_le_left _ _) (min_le_left _ _)
  have hm2 : min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ min (a1 * b2) (a2 * b2) :=
    min_le_min (min_le_right _ _) (min_le_right _ _)
  have hM1 : max (a1 * b1) (a2 * b1) ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) :=
    max_le_max (le_max_left _ _) (le_max_left _ _)
  have hM2 : max (a1 * b2) (a2 * b2) ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) :=
    max_le_max (le_max_right _ _) (le_max_right _ _)
  exact ⟨(le_min (le_trans hm1 hb1.1) (le_trans hm2 hb2.1)).trans hxy.1,
         hxy.2.trans (max_le (le_trans hb1.2 hM1) (le_trans hb2.2 hM2))⟩

lemma min_div_nonneg {u v c : ℝ} (hc : 0 ≤ c) :
    min u v / c = min (u / c) (v / c) := by
  by_cases h : u ≤ v
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hc)]
  · push Not at h; rw [min_eq_right h.le, min_eq_right (div_le_div_of_nonneg_right h.le hc)]

lemma max_div_nonneg {u v c : ℝ} (hc : 0 ≤ c) :
    max u v / c = max (u / c) (v / c) := by
  by_cases h : u ≤ v
  · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hc)]
  · push Not at h; rw [max_eq_left h.le, max_eq_left (div_le_div_of_nonneg_right h.le hc)]

lemma ivMul_mem {a b : Iv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) :
    (ivMul a b).Mem (x * y) := by
  have hS : (0 : ℝ) < SReal := SReal_pos
  have hS2 : (0 : ℝ) ≤ SReal * SReal := mul_nonneg hS.le hS.le
  have hSC : (0 : Int) < SC := by unfold SC; norm_num
  have h4 := prod_bounds_four hx.1 hx.2 hy.1 hy.2
  have hmin_cast : ((min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) : Int) : ℝ) / (SReal * SReal) =
      min (min ((a.lo : ℝ) / SReal * ((b.lo : ℝ) / SReal)) ((a.lo : ℝ) / SReal * ((b.hi : ℝ) / SReal)))
          (min ((a.hi : ℝ) / SReal * ((b.lo : ℝ) / SReal)) ((a.hi : ℝ) / SReal * ((b.hi : ℝ) / SReal))) := by
    unfold min4; simp only [Int.cast_min, Int.cast_mul, min_div_nonneg hS2]; congr 1 <;> congr 1 <;> ring
  have hmax_cast : ((max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) : Int) : ℝ) / (SReal * SReal) =
      max (max ((a.lo : ℝ) / SReal * ((b.lo : ℝ) / SReal)) ((a.lo : ℝ) / SReal * ((b.hi : ℝ) / SReal)))
          (max ((a.hi : ℝ) / SReal * ((b.lo : ℝ) / SReal)) ((a.hi : ℝ) / SReal * ((b.hi : ℝ) / SReal))) := by
    unfold max4; simp only [Int.cast_max, Int.cast_mul, max_div_nonneg hS2]; congr 1 <;> congr 1 <;> ring
  constructor
  · simp only [ivMul]
    have hf := floorDiv_le_div (min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)) SC hSC
    calc (floorDiv (min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)) SC : ℝ) / SReal
        ≤ ((min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) : Int) : ℝ) / SReal / SReal :=
          div_le_div_of_nonneg_right hf hS.le
      _ = ((min4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) : Int) : ℝ) / (SReal * SReal) := by
          rw [div_div]
      _ ≤ x * y := by rw [hmin_cast]; exact h4.1
  · simp only [ivMul]
    have hc := div_le_ceilDiv (max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)) SC hSC
    calc x * y ≤ ((max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) : Int) : ℝ) / (SReal * SReal) := by
          rw [hmax_cast]; exact h4.2
      _ = ((max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi) : Int) : ℝ) / SReal / SReal := by
          rw [div_div]
      _ ≤ (ceilDiv (max4 (a.lo * b.lo) (a.lo * b.hi) (a.hi * b.lo) (a.hi * b.hi)) SC : ℝ) / SReal :=
          div_le_div_of_nonneg_right hc hS.le

end C42a
