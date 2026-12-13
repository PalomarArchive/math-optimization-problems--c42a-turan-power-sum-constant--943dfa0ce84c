module

public import TuranPowerSum.FixedPointCore


@[expose] public section

namespace C42a

def qIv : Iv := ⟨503320000000, 503320000000⟩
def q2Iv : Iv := ⟨253331022400, 253331022400⟩
def rLo : Int := 707106781186
def rHi : Int := 707106781187
def rIv : Iv := ⟨rLo, rHi⟩
def oneIv : Iv := ⟨SC, SC⟩
def twoIv : Iv := ⟨2 * SC, 2 * SC⟩
def xiIv : Iv := ⟨3331022400, 3331022400⟩
def cIv : Iv := ⟨965300000000, 965300000000⟩
def oneMinusCIv : Iv := ⟨34700000000, 34700000000⟩
def yimMaxIv : Iv := ⟨440000000000, 440000000000⟩
def twoYimMaxIv : Iv := ⟨880000000000, 880000000000⟩
def twoQ2Iv : Iv := ⟨506662044800, 506662044800⟩
def onePlusRIv : Iv := ⟨1707106781186, 1707106781187⟩
def twoRIv : Iv := ⟨1414213562372, 1414213562374⟩
def denomVIv : Iv := ivAdd rIv (ivDivPos oneIv rIv)

def c0Hi : Int :=
  let t1 := ivDivPos (ivAdd rIv (ivConst 15 100)) (ivConst 2 3)
  let m1 := ivDivPos oneIv (ivSub oneIv rIv)
  let m2 := ivConst 2 1
  t1.hi + max m1.hi m2.hi

def m3Iv : Iv := ⟨1371142000000, 1371142000000⟩

def computeIHi (tHiIv : Iv) : Int :=
  let u := ivMul (ivPt c0Hi) tHiIv
  let u3 := ivMul (ivMul u u) u
  (ivSqrtNN (ivMul u3 m3Iv)).hi

def vUpperStepOk (tHiIv : Iv) (iHi vhPrev vhNext : Int) : Bool :=
  let sHi := rIv.hi + tHiIv.hi
  let inner := ivMul (ivPt vhPrev) (ivAdd (ivMul twoIv (ivMul xiIv (ivPt vhPrev))) (ivMul twoIv tHiIv))
  let dv := (ivSqrtNN inner).hi
  let numHi := SC + dv + (ivDivPos tHiIv rIv).hi + (ivMul rIv (ivMul (ivPt sHi) (ivPt iHi))).hi
  let candHi := (ivDivPos (ivPt numHi) denomVIv).hi
  decide (candHi ≤ vhNext)

def vLowerOk (tHiIv : Iv) (vh vLo : Int) : Bool :=
  let inner := ivMul (ivPt vh) (ivAdd (ivMul twoIv (ivMul xiIv (ivPt vh))) (ivMul twoIv tHiIv))
  let dv := (ivSqrtNN inner).hi
  let vl := (ivDivPos (ivPt (SC - dv)) denomVIv).lo
  decide (0 < vLo ∧ vLo ≤ vl)

def checkVChain : Iv → Int → Int → List Int → Int → Bool
  | tHiIv, _, vhCur, [], vLo => vLowerOk tHiIv vhCur vLo
  | tHiIv, iHi, vhCur, vhNext :: rest, vLo =>
    vUpperStepOk tHiIv iHi vhCur vhNext && checkVChain tHiIv iHi vhNext rest vLo

def checkVBounds (tHiNum iHi vLo vHi : Int) (vChain : List Int) : Bool :=
  let tHiIv := ivConst tHiNum 1000000
  let sHi := rIv.hi + tHiIv.hi
  checkVChain tHiIv iHi sHi (vChain ++ [vHi]) vLo

def checkIHi (tHiNum iHi : Int) : Bool :=
  decide (computeIHi (ivConst tHiNum 1000000) ≤ iHi)

def checkOuterArc (tLoNum tHiNum iHi vLo vHi : Int) : Bool :=
  let tIv : Iv := ⟨floorDiv (tLoNum * SC) 1000000, ceilDiv (tHiNum * SC) 1000000⟩
  let sIv := ivAdd rIv tIv
  let rV := ivDivPos sIv ⟨vLo, vHi⟩
  let baseSqLo := (ivMul (ivConst 19 100) (ivSq rV)).lo
  let baseLo := isqrtFloor (baseSqLo * SC)
  let shiftHi := (ivDivPos (ivMul (ivPt iHi) (ivAdd sIv qIv)) (ivPt vLo)).hi
  decide (0 < baseLo - shiftHi - qIv.hi)

lemma ivSq_mem {a : Iv} {x : ℝ} (hx : a.Mem x) : (ivSq a).Mem (x * x) := by
  have hS : (0 : ℝ) < SReal := SReal_pos
  have hSC : (0 : Int) < SC := by unfold SC; norm_num
  unfold ivSq
  split_ifs with h1 h2
  · have hlo0 : (0 : ℝ) ≤ (a.lo : ℝ) / SReal := div_nonneg (by exact_mod_cast h1) hS.le
    have hx0 : (0 : ℝ) ≤ x := le_trans hlo0 hx.1
    constructor
    · have hf := floorDiv_le_div (a.lo * a.lo) SC hSC
      calc (floorDiv (a.lo * a.lo) SC : ℝ) / SReal
          ≤ ((a.lo * a.lo : Int) : ℝ) / SReal / SReal := div_le_div_of_nonneg_right hf hS.le
        _ = ((a.lo : ℝ) / SReal) * ((a.lo : ℝ) / SReal) := by push_cast; ring
        _ ≤ x * x := mul_le_mul hx.1 hx.1 hlo0 hx0
    · have hc := div_le_ceilDiv (a.hi * a.hi) SC hSC
      calc x * x ≤ ((a.hi : ℝ) / SReal) * ((a.hi : ℝ) / SReal) :=
            mul_le_mul hx.2 hx.2 hx0 (le_trans hx0 hx.2)
        _ = ((a.hi * a.hi : Int) : ℝ) / SReal / SReal := by push_cast; ring
        _ ≤ (ceilDiv (a.hi * a.hi) SC : ℝ) / SReal := div_le_div_of_nonneg_right hc hS.le
  · have hhi0 : (a.hi : ℝ) / SReal ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h2) hS.le
    have hx0 : x ≤ 0 := le_trans hx.2 hhi0
    have hnx1 : -((a.hi : ℝ) / SReal) ≤ -x := neg_le_neg hx.2
    have hnx2 : -x ≤ -((a.lo : ℝ) / SReal) := neg_le_neg hx.1
    constructor
    · have hf := floorDiv_le_div (a.hi * a.hi) SC hSC
      calc (floorDiv (a.hi * a.hi) SC : ℝ) / SReal
          ≤ ((a.hi * a.hi : Int) : ℝ) / SReal / SReal := div_le_div_of_nonneg_right hf hS.le
        _ = (-((a.hi : ℝ) / SReal)) * (-((a.hi : ℝ) / SReal)) := by push_cast; ring
        _ ≤ (-x) * (-x) := mul_le_mul hnx1 hnx1 (by linarith) (by linarith)
        _ = x * x := by ring
    · have hc := div_le_ceilDiv (a.lo * a.lo) SC hSC
      calc x * x = (-x) * (-x) := by ring
        _ ≤ (-((a.lo : ℝ) / SReal)) * (-((a.lo : ℝ) / SReal)) :=
            mul_le_mul hnx2 hnx2 (by linarith) (by linarith)
        _ = ((a.lo * a.lo : Int) : ℝ) / SReal / SReal := by push_cast; ring
        _ ≤ (ceilDiv (a.lo * a.lo) SC : ℝ) / SReal := div_le_div_of_nonneg_right hc hS.le
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact mul_self_nonneg x
    · set m : Int := max (-a.lo) a.hi
      have hxm : |x| ≤ (m : ℝ) / SReal := by
        rw [abs_le]
        have hml : -(m : ℝ) ≤ (a.lo : ℝ) := by
          have : -a.lo ≤ m := le_max_left _ _
          have : (-(a.lo : ℝ)) ≤ (m : ℝ) := by exact_mod_cast this
          linarith
        have hmr : (a.hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right (-a.lo) a.hi
        exact ⟨le_trans (by rw [← neg_div]; exact div_le_div_of_nonneg_right hml hS.le) hx.1,
               le_trans hx.2 (div_le_div_of_nonneg_right hmr hS.le)⟩
      have hc := div_le_ceilDiv (m * m) SC hSC
      calc x * x = |x| * |x| := (abs_mul_abs_self x).symm
        _ ≤ ((m : ℝ) / SReal) * ((m : ℝ) / SReal) :=
            mul_le_mul hxm hxm (abs_nonneg x) (le_trans (abs_nonneg x) hxm)
        _ = ((m * m : Int) : ℝ) / SReal / SReal := by push_cast; ring
        _ ≤ (ceilDiv (m * m) SC : ℝ) / SReal := div_le_div_of_nonneg_right hc hS.le

lemma ivDivPos_mem {a b : Iv} {x y : ℝ} (hx : a.Mem x) (hy : b.Mem y) (hb : 0 < b.lo) :
    (ivDivPos a b).Mem (x / y) := by
  have hS : (0 : ℝ) < SReal := SReal_pos
  have hblo : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb
  have hbloS : (0 : ℝ) < (b.lo : ℝ) / SReal := div_pos hblo hS
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le hbloS hy.1
  have hbhiS : (0 : ℝ) < (b.hi : ℝ) / SReal := lt_of_lt_of_le hypos hy.2
  have hbhi : (0 : Int) < b.hi := by
    have : (0 : ℝ) < (b.hi : ℝ) := by nlinarith [div_mul_cancel₀ (b.hi : ℝ) hS.ne']
    exact_mod_cast this
  have hbhiR : (0 : ℝ) < (b.hi : ℝ) := by exact_mod_cast hbhi
  constructor
  · simp only [ivDivPos]
    split_ifs with h1
    · have hf := floorDiv_le_div (a.lo * SC) b.hi hbhi
      have h1R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast h1
      calc (floorDiv (a.lo * SC) b.hi : ℝ) / SReal
          ≤ ((a.lo * SC : Int) : ℝ) / (b.hi : ℝ) / SReal := div_le_div_of_nonneg_right hf hS.le
        _ = ((a.lo : ℝ) / SReal) / ((b.hi : ℝ) / SReal) := by push_cast; field_simp [hS.ne', hbhiR.ne']
        _ ≤ x / y := by
            rw [div_le_div_iff₀ hbhiS hypos]
            exact mul_le_mul hx.1 hy.2 hypos.le (le_trans (div_nonneg h1R hS.le) hx.1)
    · have hf := floorDiv_le_div (a.lo * SC) b.lo hb
      have h1R : (a.lo : ℝ) ≤ 0 := by exact_mod_cast (by omega : a.lo < 0).le
      calc (floorDiv (a.lo * SC) b.lo : ℝ) / SReal
          ≤ ((a.lo * SC : Int) : ℝ) / (b.lo : ℝ) / SReal := div_le_div_of_nonneg_right hf hS.le
        _ = ((a.lo : ℝ) / SReal) / ((b.lo : ℝ) / SReal) := by push_cast; field_simp [hS.ne', hblo.ne']
        _ ≤ ((a.lo : ℝ) / SReal) / y := by
            rw [div_le_div_iff₀ hbloS hypos]; nlinarith [hy.1, div_nonpos_of_nonpos_of_nonneg h1R hS.le]
        _ ≤ x / y := div_le_div_of_nonneg_right hx.1 hypos.le
  · simp only [ivDivPos]
    split_ifs with h2
    · have hc := div_le_ceilDiv (a.hi * SC) b.lo hb
      have h2R : (0 : ℝ) ≤ (a.hi : ℝ) := by exact_mod_cast h2
      calc x / y ≤ ((a.hi : ℝ) / SReal) / y := div_le_div_of_nonneg_right hx.2 hypos.le
        _ ≤ ((a.hi : ℝ) / SReal) / ((b.lo : ℝ) / SReal) := by
            rw [div_le_div_iff₀ hypos hbloS]; exact mul_le_mul_of_nonneg_left hy.1 (div_nonneg h2R hS.le)
        _ = ((a.hi * SC : Int) : ℝ) / (b.lo : ℝ) / SReal := by push_cast; field_simp [hS.ne', hblo.ne']
        _ ≤ (ceilDiv (a.hi * SC) b.lo : ℝ) / SReal := div_le_div_of_nonneg_right hc hS.le
    · have hc := div_le_ceilDiv (a.hi * SC) b.hi hbhi
      have h2R : (a.hi : ℝ) ≤ 0 := by exact_mod_cast (by omega : a.hi < 0).le
      calc x / y ≤ ((a.hi : ℝ) / SReal) / y := div_le_div_of_nonneg_right hx.2 hypos.le
        _ ≤ ((a.hi : ℝ) / SReal) / ((b.hi : ℝ) / SReal) := by
            rw [div_le_div_iff₀ hypos hbhiS]; nlinarith [hy.2, div_nonpos_of_nonpos_of_nonneg h2R hS.le]
        _ = ((a.hi * SC : Int) : ℝ) / (b.hi : ℝ) / SReal := by push_cast; field_simp [hS.ne', hbhiR.ne']
        _ ≤ (ceilDiv (a.hi * SC) b.hi : ℝ) / SReal := div_le_div_of_nonneg_right hc hS.le

lemma isqrtFloor_nonneg (n : Int) : 0 ≤ isqrtFloor n := by
  unfold isqrtFloor; dsimp only; split_ifs
  · exact Int.natCast_nonneg _
  · exact le_rfl
  · exact le_rfl

lemma isqrtFloor_sq_le (n : Int) (hn : 0 ≤ n) : isqrtFloor n * isqrtFloor n ≤ n := by
  unfold isqrtFloor; dsimp only; split_ifs with h1 h2
  · have h4 : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
    have h3 : (newtonIter 12 n.toNat (isqrtInit n.toNat) *
        newtonIter 12 n.toNat (isqrtInit n.toNat) : Int) ≤ (n.toNat : Int) := by exact_mod_cast h2
    have h5 : Int.ofNat (newtonIter 12 n.toNat (isqrtInit n.toNat)) *
        Int.ofNat (newtonIter 12 n.toNat (isqrtInit n.toNat)) =
        (newtonIter 12 n.toNat (isqrtInit n.toNat) *
          newtonIter 12 n.toNat (isqrtInit n.toNat) : Int) := rfl
    omega
  · omega
  · omega

lemma isqrtCeil_nonneg (n : Int) : 0 ≤ isqrtCeil n := by
  unfold isqrtCeil; dsimp only; split_ifs
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact Int.natCast_nonneg _
  · exact le_rfl

lemma le_isqrtCeil_sq (n : Int) (hn : 0 ≤ n) : n ≤ isqrtCeil n * isqrtCeil n := by
  unfold isqrtCeil; dsimp only; split_ifs with h1 h2 h3
  · have h4 : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
    have h5 : (n.toNat : Int) ≤ (newtonIter 12 n.toNat (isqrtInit n.toNat) *
        newtonIter 12 n.toNat (isqrtInit n.toNat) : Int) := by exact_mod_cast h2
    have h6 : Int.ofNat (newtonIter 12 n.toNat (isqrtInit n.toNat)) *
        Int.ofNat (newtonIter 12 n.toNat (isqrtInit n.toNat)) =
        (newtonIter 12 n.toNat (isqrtInit n.toNat) *
          newtonIter 12 n.toNat (isqrtInit n.toNat) : Int) := rfl
    omega
  · have h4 : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
    have h5 : (n.toNat : Int) ≤ ((newtonIter 12 n.toNat (isqrtInit n.toNat) + 1) *
        (newtonIter 12 n.toNat (isqrtInit n.toNat) + 1) : Int) := by exact_mod_cast h3
    have h6 : Int.ofNat (newtonIter 12 n.toNat (isqrtInit n.toNat) + 1) *
        Int.ofNat (newtonIter 12 n.toNat (isqrtInit n.toNat) + 1) =
        ((newtonIter 12 n.toNat (isqrtInit n.toNat) + 1) *
          (newtonIter 12 n.toNat (isqrtInit n.toNat) + 1) : Int) := rfl
    omega
  · have h4 : (n.toNat : Int) = n := Int.toNat_of_nonneg hn
    have h5 : n.toNat ≤ (n.toNat + 1) * (n.toNat + 1) := by nlinarith
    have h6 : (n.toNat : Int) ≤ ((n.toNat + 1) * (n.toNat + 1) : Int) := by exact_mod_cast h5
    have h7 : Int.ofNat (n.toNat + 1) * Int.ofNat (n.toNat + 1) =
        ((n.toNat + 1) * (n.toNat + 1) : Int) := rfl
    omega
  · omega

lemma ivSqrtNN_mem {a : Iv} {x : ℝ} (hx : a.Mem x) :
    (ivSqrtNN a).Mem (Real.sqrt (max 0 x)) := by
  have hS : (0 : ℝ) < SReal := SReal_pos
  constructor
  · simp only [ivSqrtNN, ivSqrtLo]; split_ifs with h1
    · have hnn : 0 ≤ a.lo * SC := by unfold SC; nlinarith
      have hflR : (isqrtFloor (a.lo * SC) : ℝ) * (isqrtFloor (a.lo * SC) : ℝ) ≤ (a.lo : ℝ) * SReal := by
        exact_mod_cast isqrtFloor_sq_le (a.lo * SC) hnn
      have hsq : ((isqrtFloor (a.lo * SC) : ℝ) / SReal) ^ 2 ≤ max 0 x := by
        calc ((isqrtFloor (a.lo * SC) : ℝ) / SReal) ^ 2
            = ((isqrtFloor (a.lo * SC) : ℝ) * (isqrtFloor (a.lo * SC) : ℝ)) / (SReal * SReal) := by ring
          _ ≤ ((a.lo : ℝ) * SReal) / (SReal * SReal) := div_le_div_of_nonneg_right hflR (mul_nonneg hS.le hS.le)
          _ = (a.lo : ℝ) / SReal := by field_simp [hS.ne']
          _ ≤ x := hx.1
          _ ≤ max 0 x := le_max_right _ _
      exact (Real.le_sqrt (div_nonneg (by exact_mod_cast isqrtFloor_nonneg _) hS.le) (le_max_left _ _)).2 hsq
    · simp only [Int.cast_zero, zero_div]; exact Real.sqrt_nonneg _
  · simp only [ivSqrtNN, ivSqrtHi]; split_ifs with h2
    · have hnn : 0 ≤ a.hi * SC := by unfold SC; nlinarith
      have hclR : (a.hi : ℝ) * SReal ≤ (isqrtCeil (a.hi * SC) : ℝ) * (isqrtCeil (a.hi * SC) : ℝ) := by
        exact_mod_cast le_isqrtCeil_sq (a.hi * SC) hnn
      have hhi_le : (a.hi : ℝ) / SReal ≤ ((isqrtCeil (a.hi * SC) : ℝ) / SReal) ^ 2 := by
        calc (a.hi : ℝ) / SReal = ((a.hi : ℝ) * SReal) / (SReal * SReal) := by field_simp [hS.ne']
          _ ≤ ((isqrtCeil (a.hi * SC) : ℝ) * (isqrtCeil (a.hi * SC) : ℝ)) / (SReal * SReal) :=
              div_le_div_of_nonneg_right hclR (mul_nonneg hS.le hS.le)
          _ = ((isqrtCeil (a.hi * SC) : ℝ) / SReal) ^ 2 := by ring
      exact (Real.sqrt_le_iff).2 ⟨div_nonneg (by exact_mod_cast isqrtCeil_nonneg _) hS.le, max_le (sq_nonneg _) (le_trans hx.2 hhi_le)⟩
    · simp only [Int.cast_zero, zero_div]
      have hx0 : x ≤ 0 := le_trans hx.2 (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast (not_lt.1 h2)) hS.le)
      rw [max_eq_left hx0, Real.sqrt_zero]

lemma ivSqrtNN_mem_of_nonneg {a : Iv} {x : ℝ} (hx : a.Mem x) (hnn : 0 ≤ x) :
    (ivSqrtNN a).Mem (Real.sqrt x) := by
  have h := ivSqrtNN_mem hx; rwa [max_eq_right hnn] at h

lemma ivClampNN_mem {a : Iv} {x : ℝ} (hx : a.Mem x) : (ivClampNN a).Mem (max 0 x) := by
  constructor <;> (simp only [ivClampNN, Int.cast_max, Int.cast_zero]; rw [max_div_nonneg SReal_pos.le, zero_div])
  · exact max_le_max le_rfl hx.1
  · exact max_le_max le_rfl hx.2

lemma ivDyadic_mem (idx shift : Nat) {x : ℝ}
    (h1 : (idx : ℝ) / (2 : ℝ) ^ shift ≤ x) (h2 : x ≤ ((idx + 1 : Nat) : ℝ) / (2 : ℝ) ^ shift) :
    (ivDyadic idx shift).Mem x := by
  have hS : (0 : ℝ) < SReal := SReal_pos
  have hd : (0 : Int) < Int.ofNat (2 ^ shift) := by
    rw [Int.ofNat_eq_natCast]; exact Int.natCast_pos.2 (Nat.two_pow_pos shift)
  have hdR : ((Int.ofNat (2 ^ shift) : Int) : ℝ) = (2 : ℝ) ^ shift := by
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]
  have hiR : ((Int.ofNat idx : Int) : ℝ) = (idx : ℝ) := by rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  have hi1R : ((Int.ofNat (idx + 1) : Int) : ℝ) = ((idx + 1 : Nat) : ℝ) := by rw [Int.ofNat_eq_natCast, Int.cast_natCast]
  constructor
  · simp only [ivDyadic]
    have hf := floorDiv_le_div (Int.ofNat idx * SC) (Int.ofNat (2 ^ shift)) hd
    calc (floorDiv (Int.ofNat idx * SC) (Int.ofNat (2 ^ shift)) : ℝ) / SReal
        ≤ ((Int.ofNat idx * SC : Int) : ℝ) / ((Int.ofNat (2 ^ shift) : Int) : ℝ) / SReal := div_le_div_of_nonneg_right hf hS.le
      _ = (idx : ℝ) / (2 : ℝ) ^ shift := by rw [Int.cast_mul, hiR, hdR]; field_simp [hS.ne']
      _ ≤ x := h1
  · simp only [ivDyadic]
    have hc := div_le_ceilDiv (Int.ofNat (idx + 1) * SC) (Int.ofNat (2 ^ shift)) hd
    calc x ≤ ((idx + 1 : Nat) : ℝ) / (2 : ℝ) ^ shift := h2
      _ = ((Int.ofNat (idx + 1) * SC : Int) : ℝ) / ((Int.ofNat (2 ^ shift) : Int) : ℝ) / SReal := by rw [Int.cast_mul, hi1R, hdR]; field_simp [hS.ne']
      _ ≤ (ceilDiv (Int.ofNat (idx + 1) * SC) (Int.ofNat (2 ^ shift)) : ℝ) / SReal := div_le_div_of_nonneg_right hc hS.le

lemma qIv_mem : qIv.Mem ((12583 : ℝ) / 25000) := by constructor <;> (unfold qIv SReal SC; norm_num)
lemma q2Iv_mem : q2Iv.Mem (((12583 : ℝ) / 25000) ^ 2) := by constructor <;> (unfold q2Iv SReal SC; norm_num)
lemma xiIv_mem : xiIv.Mem (((12583 : ℝ) / 25000) ^ 2 - 1 / 4) := by constructor <;> (unfold xiIv SReal SC; norm_num)
lemma cIv_mem : cIv.Mem ((9653 : ℝ) / 10000) := by constructor <;> (unfold cIv SReal SC; norm_num)
lemma oneMinusCIv_mem : oneMinusCIv.Mem (1 - (9653 : ℝ) / 10000) := by constructor <;> (unfold oneMinusCIv SReal SC; norm_num)
lemma oneIv_mem : oneIv.Mem (1 : ℝ) := by constructor <;> (unfold oneIv SReal SC; norm_num)
lemma twoIv_mem : twoIv.Mem (2 : ℝ) := by constructor <;> (unfold twoIv SReal SC; norm_num)
lemma yimMaxIv_mem : yimMaxIv.Mem ((44 : ℝ) / 100) := by constructor <;> (unfold yimMaxIv SReal SC; norm_num)
lemma twoYimMaxIv_mem : twoYimMaxIv.Mem (2 * ((44 : ℝ) / 100)) := by constructor <;> (unfold twoYimMaxIv SReal SC; norm_num)
lemma twoQ2Iv_mem : twoQ2Iv.Mem (2 * ((12583 : ℝ) / 25000) ^ 2) := by constructor <;> (unfold twoQ2Iv SReal SC; norm_num)
lemma m3Iv_mem : m3Iv.Mem ((1371142 : ℝ) / 1000000) := by constructor <;> (unfold m3Iv SReal SC; norm_num)

lemma rIv_mem : rIv.Mem (1 / Real.sqrt 2) := by
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · change ((707106781186 : Int) : ℝ) / SReal ≤ 1 / Real.sqrt 2
    unfold SReal SC; rw [div_le_div_iff₀ (by norm_num) h2]
    have hlt : ((707106781186 : ℝ) * Real.sqrt 2) ^ 2 ≤ (1000000000000 : ℝ) ^ 2 := by rw [mul_pow, hsq]; norm_num
    have hpos : (0 : ℝ) ≤ (707106781186 : ℝ) * Real.sqrt 2 := by positivity
    push_cast; nlinarith [sq_nonneg ((707106781186 : ℝ) * Real.sqrt 2 - 1000000000000)]
  · change 1 / Real.sqrt 2 ≤ ((707106781187 : Int) : ℝ) / SReal
    unfold SReal SC; rw [div_le_div_iff₀ h2 (by norm_num)]
    have hlt : (1000000000000 : ℝ) ^ 2 ≤ ((707106781187 : ℝ) * Real.sqrt 2) ^ 2 := by rw [mul_pow, hsq]; norm_num
    have hpos : (0 : ℝ) ≤ (707106781187 : ℝ) * Real.sqrt 2 := by positivity
    push_cast; nlinarith [sq_nonneg ((707106781187 : ℝ) * Real.sqrt 2 - 1000000000000)]

lemma onePlusRIv_mem : onePlusRIv.Mem (1 + 1 / Real.sqrt 2) := by
  have h := rIv_mem; dsimp [Iv.Mem, rIv, rLo, rHi, SReal, SC] at h
  constructor <;> (dsimp [Iv.Mem, onePlusRIv, SReal, SC]; push_cast at h ⊢; linarith [h.1, h.2])

lemma twoRIv_mem : twoRIv.Mem (2 * (1 / Real.sqrt 2)) := by
  have h := rIv_mem; dsimp [Iv.Mem, rIv, rLo, rHi, SReal, SC] at h
  constructor <;> (dsimp [Iv.Mem, twoRIv, SReal, SC]; push_cast at h ⊢; linarith [h.1, h.2])

lemma denomVIv_mem : denomVIv.Mem (1 / Real.sqrt 2 + 1 / (1 / Real.sqrt 2)) :=
  ivAdd_mem rIv_mem (ivDivPos_mem oneIv_mem rIv_mem (by unfold rIv rLo; norm_num))

end C42a
