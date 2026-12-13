module

public import TuranPowerSum.IntervalChecksAndMem


@[expose] public section

namespace C42a

structure Box7 where
  i0 : Nat
  s0 : Nat
  i1 : Nat
  s1 : Nat
  i2 : Nat
  s2 : Nat
  i3 : Nat
  s3 : Nat
  i4 : Nat
  s4 : Nat
  i5 : Nat
  s5 : Nat
  i6 : Nat
  s6 : Nat
  deriving DecidableEq, Repr

def unitBox7 : Box7 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def bx (w : Nat) : Box7 :=
  let i0 := w % 4096; let w1 := w / 4096
  let s0 := w1 % 16; let w2 := w1 / 16
  let i6 := w2 % 256; let w3 := w2 / 256
  let s6 := w3 % 16; let w4 := w3 / 16
  let i5 := w4 % 256; let w5 := w4 / 256
  let s5 := w5 % 16; let w6 := w5 / 16
  let i1 := w6 % 16; let w7 := w6 / 16
  let s1 := w7 % 16; let w8 := w7 / 16
  let i4 := w8 % 16; let w9 := w8 / 16
  let s4 := w9 % 16; let w10 := w9 / 16
  let i2 := w10 % 16; let w11 := w10 / 16
  let s2 := w11 % 16; let w12 := w11 / 16
  let i3 := w12 % 16; let s3 := w12 / 16 % 16
  ⟨i0, s0, i1, s1, i2, s2, i3, s3, i4, s4, i5, s5, i6, s6⟩

def splitLeft (b : Box7) (d : Nat) : Box7 :=
  match d with
  | 0 => { b with i0 := b.i0 * 2, s0 := b.s0 + 1 }
  | 1 => { b with i1 := b.i1 * 2, s1 := b.s1 + 1 }
  | 2 => { b with i2 := b.i2 * 2, s2 := b.s2 + 1 }
  | 3 => { b with i3 := b.i3 * 2, s3 := b.s3 + 1 }
  | 4 => { b with i4 := b.i4 * 2, s4 := b.s4 + 1 }
  | 5 => { b with i5 := b.i5 * 2, s5 := b.s5 + 1 }
  | _ => { b with i6 := b.i6 * 2, s6 := b.s6 + 1 }

def splitRight (b : Box7) (d : Nat) : Box7 :=
  match d with
  | 0 => { b with i0 := b.i0 * 2 + 1, s0 := b.s0 + 1 }
  | 1 => { b with i1 := b.i1 * 2 + 1, s1 := b.s1 + 1 }
  | 2 => { b with i2 := b.i2 * 2 + 1, s2 := b.s2 + 1 }
  | 3 => { b with i3 := b.i3 * 2 + 1, s3 := b.s3 + 1 }
  | 4 => { b with i4 := b.i4 * 2 + 1, s4 := b.s4 + 1 }
  | 5 => { b with i5 := b.i5 * 2 + 1, s5 := b.s5 + 1 }
  | _ => { b with i6 := b.i6 * 2 + 1, s6 := b.s6 + 1 }

def unsplitBox (b : Box7) (d : Nat) : Box7 :=
  match d with
  | 0 => { b with i0 := b.i0 / 2, s0 := b.s0 - 1 }
  | 1 => { b with i1 := b.i1 / 2, s1 := b.s1 - 1 }
  | 2 => { b with i2 := b.i2 / 2, s2 := b.s2 - 1 }
  | 3 => { b with i3 := b.i3 / 2, s3 := b.s3 - 1 }
  | 4 => { b with i4 := b.i4 / 2, s4 := b.s4 - 1 }
  | 5 => { b with i5 := b.i5 / 2, s5 := b.s5 - 1 }
  | _ => { b with i6 := b.i6 / 2, s6 := b.s6 - 1 }

def m2aCand (cn cd sHi q0Hi wSubLo tTermHi : Int) (gamM vM : Iv) : Int :=
  let cSh := ivConst cn cd
  let coeff := ivConst (cd * cd - 3 * cn * cd + 3 * cn * cn) (3 * cd * cd)
  let b2r := (ivMul cSh (ivMul (ivSub gamM rIv) vM)).hi +
    ivSqrtHi (ivMul (ivPt sHi) (ivMul coeff (ivPt q0Hi)))
  ceilDiv (SC - wSubLo + 4 * b2r + tTermHi) 5

def selectM2Hi (m2Mode sHi q0Hi remVarHi vHi wSubLo tTermHi : Int) (mNorm gamM vM : Iv) : Int :=
  if m2Mode == 0 then mNorm.hi
  else if m2Mode == 1 then
    let rg := ivMul rIv gamM
    if !(decide (0 < rg.lo)) then mNorm.hi
    else
      let b2g := ivSqrtHi (ivDivPos
        (ivMul (ivPt sHi) (ivMul (ivPt remVarHi) (ivPt vHi)))
        ⟨12 * SC, 12 * SC⟩)
      let cg := ivDivPos twoIv rg
      let numM2b := ivAdd (ivPt (SC - wSubLo + tTermHi)) (ivMul cg (ivPt b2g))
      (ivDivPos numM2b (ivAdd oneIv cg)).hi
  else if m2Mode == 2 then m2aCand 0 1 sHi q0Hi wSubLo tTermHi gamM vM
  else if m2Mode == 3 then m2aCand 1 5 sHi q0Hi wSubLo tTermHi gamM vM
  else if m2Mode == 4 then m2aCand 2 5 sHi q0Hi wSubLo tTermHi gamM vM
  else if m2Mode == 5 then m2aCand 1 2 sHi q0Hi wSubLo tTermHi gamM vM
  else mNorm.hi

def checkRule2 (c1Re c1Im c2Re c2Im : Iv) (kHi r2Hi bHi : Int) : Bool :=
  let distLo := ivSqrtLo (ivAdd (ivSq (ivSub c1Re c2Re)) (ivSq (ivSub c1Im c2Im)))
  let c2AbsLo := ivSqrtLo (ivAdd (ivSq c2Re) (ivSq c2Im))
  let mLb := max 0 (c2AbsLo - r2Hi)
  let remQHi := max 0 (q2Iv.hi - (ivSq (ivPt mLb)).lo)
  let margin := distLo - r2Hi - bHi - (ivMul (ivPt kHi) (ivPt (ivSqrtHi (ivPt remQHi)))).hi
  decide (0 < margin)

def checkRule3 (c1Re c1Im c2Re c2Im : Iv) (kHi r2Hi bHi er ei mr mi : Int) : Bool :=
  forceIv (ivConst er 10000) fun eRawRe =>
  forceIv (ivConst ei 10000) fun eRawIm =>
  forceIv (ivAdd (ivSq eRawRe) (ivSq eRawIm)) fun enSq =>
  if !(decide (0 < enSq.lo)) then false
  else
    forceIv (ivSqrtNN enSq) fun en =>
    if !(decide (0 < en.lo)) then false
    else
      forceIv (ivDivPos eRawRe en) fun eRe =>
      forceIv (ivDivPos eRawIm en) fun eIm =>
      forceIv (ivConst mr 10000) fun m0Re =>
      forceIv (ivConst mi 10000) fun m0Im =>
      forceIv (ivSub q2Iv (ivAdd (ivSq m0Re) (ivSq m0Im))) fun s0Sq =>
      if !(decide (0 < s0Sq.lo)) then false
      else
        forceIv (ivSqrtNN s0Sq) fun s0 =>
        if !(decide (0 < s0.lo)) then false
        else
          forceIv (ivDivPos (ivPt kHi) s0) fun ks =>
          forceIv (ivSub eRe (ivMul ks m0Re)) fun wRe =>
          forceIv (ivSub eIm (ivMul ks m0Im)) fun wIm =>
          let wAbsHi := ivSqrtHi (ivAdd (ivSq wRe) (ivSq wIm))
          let t1 := ivAdd (ivMul c1Re eRe) (ivMul c1Im eIm)
          let t2 := ivAdd (ivMul c2Re wRe) (ivMul c2Im wIm)
          let phiLo := t1.lo - t2.hi - (ivMul ks q2Iv).hi -
            (ivMul (ivPt r2Hi) (ivPt wAbsHi)).hi - bHi
          decide (0 < phiLo)

def checkStage2Disks (tIv s v invK th z h yIm yRe vM mNorm gam gamM
    reMu imMu rV tauK w0Re w0Im w0Sq pIv scaleV : Iv)
    (q0Hi remVarHi kHi rule m2Mode er ei mr mi : Int) : Bool :=
  let wSubBase := max 0 (ivDivPos (ivSub v (ivMul th tIv)) rIv).lo
  let wSubLo := (ivMul (ivPt wSubBase) (ivPt invK.lo)).lo
  let minHtHi := min th.hi (SC / 2)
  let tTermHi := (ivDivPos (ivMul twoIv (ivMul (ivPt minHtHi) (ivPt tIv.hi))) rIv).hi
  forceInt (selectM2Hi m2Mode s.hi q0Hi remVarHi v.hi wSubLo tTermHi mNorm gamM vM) fun m2Hi =>
  forceIv (ivSub rV (ivMul h yRe)) fun rhyRe =>
  forceIv (ivNeg (ivMul h yIm)) fun rhyIm =>
  let dSqLo := max 0 (ivAdd (ivSq rhyRe) (ivSq rhyIm)).lo
  let sig2Hi := max 0 (ivMul (ivSub oneIv z) pIv).hi
  let radArgHi := max 0 (m2Hi - (ivMul (ivSq (ivPt v.lo)) (ivPt dSqLo)).lo)
  let bUHi := (ivMul tauK (ivMul s qIv)).hi
  forceIv (ivMul gam v) fun gamV =>
  if !(decide (0 < gamV.lo)) then false
  else
  forceInt ((ivDivPos (ivMul scaleV (ivPt (ivSqrtHi (ivMul (ivPt sig2Hi) (ivPt radArgHi)))))
    gamV).hi + bUHi) fun bHi =>
  forceIv (ivDivPos (ivMul scaleV rIv) gam) fun fac1 =>
  forceIv (ivMul fac1 (ivSub (ivMul reMu rhyRe) (ivMul imMu rhyIm))) fun c1Re =>
  forceIv (ivMul fac1 (ivAdd (ivMul reMu rhyIm) (ivMul imMu rhyRe))) fun c1Im =>
  forceIv (ivMul h w0Re) fun c2Re =>
  forceIv (ivMul h w0Im) fun c2Im =>
  forceInt (ivSqrtHi (ivClampNN (ivMul (ivSub oneIv (ivSq h)) (ivSub q2Iv w0Sq)))) fun r2Hi =>
  if rule == 2 then checkRule2 c1Re c1Im c2Re c2Im kHi r2Hi bHi
  else if rule == 3 then checkRule3 c1Re c1Im c2Re c2Im kHi r2Hi bHi er ei mr mi
  else false

def checkLeafStage2 (tIv s v invK th z uRe h yIm yRe vM mNorm gam gamM : Iv)
    (rule m2Mode er ei mr mi : Int) : Bool :=
  let thDiffLo := max 0 (ivSub th invK).lo
  let subThLo := (ivMul twoQ2Iv (ivMul onePlusRIv (ivMul (ivPt thDiffLo) (ivPt tIv.lo)))).lo
  forceIv (ivSub (ivAdd (ivMul twoIv (ivMul xiIv vM))
      (ivMul twoIv (ivMul (ivSub oneIv invK) tIv))) (ivPt subThLo)) fun q0Raw =>
  forceIv (ivSub q0Raw (ivMul (ivSq (ivSub gamM rIv)) vM)) fun remNum =>
  if rule == 0 then decide (remNum.hi < 0)
  else
    forceInt (max 0 q0Raw.hi) fun q0Hi =>
    forceInt (max 0 (ivDivPos remNum v).hi) fun remVarHi =>
    forceIv (ivDivPos vM v) fun scaleV =>
    forceInt (ivDivPos (ivMul scaleV (ivPt (ivSqrtHi (ivPt remVarHi)))) gam).hi fun kHi =>
    forceIv (ivClampNN (ivSub q2Iv (ivDivPos (ivSq s) twoIv))) fun pIv =>
    forceIv (ivMul z pIv) fun zP =>
    forceIv (ivSqrtNN (ivMul twoIv zP)) fun sq2zP =>
    forceIv (ivMul uRe sq2zP) fun uSq =>
    forceIv (ivDivPos (ivAdd s uSq) twoRIv) fun reMu =>
    forceIv (ivSqrtNN (ivAdd (ivDivPos (ivSq (ivSub s uSq)) twoIv)
      (ivMul twoIv (ivMul (ivClampNN (ivSub oneIv (ivSq uRe))) zP)))) fun imMu =>
    forceIv (ivDivPos s v) fun rV =>
    forceIv (ivDivPos invK v) fun tauK =>
    forceIv (ivSub s (ivMul rIv reMu)) fun srRe =>
    forceIv (ivNeg (ivMul rIv imMu)) fun srIm =>
    forceIv (ivSub (ivSub (ivMul twoIv h) (ivMul rV yRe))
      (ivMul tauK (ivSub (ivMul yRe srRe) (ivMul yIm srIm)))) fun w0Re =>
    forceIv (ivSub (ivNeg (ivMul rV yIm))
      (ivMul tauK (ivAdd (ivMul yIm srRe) (ivMul yRe srIm)))) fun w0Im =>
    forceIv (ivAdd (ivSq w0Re) (ivSq w0Im)) fun w0Sq =>
    if rule == 1 then decide (0 < w0Sq.lo - q2Iv.hi)
    else
      checkStage2Disks tIv s v invK th z h yIm yRe vM mNorm gam gamM
        reMu imMu rV tauK w0Re w0Im w0Sq pIv scaleV q0Hi remVarHi kHi rule m2Mode er ei mr mi

def checkLeaf (tIv : Iv) (iHi vLo vHi : Int) (b : Box7)
    (rule m2Mode er ei mr mi : Int) : Bool :=
  forceIv (ivAdd (ivPt vLo) (ivMul (ivDyadic b.i0 b.s0) (ivPt (vHi - vLo)))) fun v =>
  forceIv (ivMul (ivDyadic b.i1 b.s1) (ivPt iHi)) fun invK =>
  forceIv (ivDyadic b.i2 b.s2) fun th =>
  forceIv (ivDyadic b.i3 b.s3) fun z =>
  forceIv (ivSub (ivMul twoIv (ivDyadic b.i4 b.s4)) oneIv) fun uRe =>
  forceIv (ivAdd cIv (ivMul (ivDyadic b.i5 b.s5) oneMinusCIv)) fun h =>
  forceIv (ivSub (ivMul twoYimMaxIv (ivDyadic b.i6 b.s6)) yimMaxIv) fun yIm =>
  forceIv (ivSqrtNN (ivSub oneIv (ivSq yIm))) fun yRe =>
  forceIv (ivAdd rIv tIv) fun s =>
  forceIv (ivSub v (ivMul s invK)) fun vM =>
  forceIv (ivAdd (ivSub oneIv (ivDivPos v rIv)) (ivDivPos (ivMul th tIv) rIv)) fun mNorm =>
  if rule == -1 then
    decide (vM.hi ≤ 0 ∨ mNorm.hi ≤ 0)
  else if !(decide (0 < vM.lo ∧ 0 < mNorm.lo ∧ 0 < v.lo)) then
    false
  else
    forceIv (ivDivPos mNorm v) fun gam =>
    forceIv (ivDivPos mNorm vM) fun gamM =>
    if !(decide (0 < gam.lo ∧ 0 < gamM.lo)) then
      false
    else
      checkLeafStage2 tIv s v invK th z uRe h yIm yRe vM mNorm gam gamM rule m2Mode er ei mr mi

structure CellCert where
  box    : Box7
  rule   : Int
  m2Mode : Int
  er     : Int
  ei     : Int
  mr     : Int
  mi     : Int
  merges : List Nat
  deriving DecidableEq, Repr

def c0 (code : Nat) (ms : List Nat) : CellCert :=
  ⟨bx (code / 32), Int.ofNat ((code / 8) % 4), Int.ofNat (code % 8), 0, 0, 0, 0, ms⟩

def c3 (code : Nat) (er ei mr mi : Int) (ms : List Nat) : CellCert :=
  ⟨bx (code / 32), Int.ofNat ((code / 8) % 4), Int.ofNat (code % 8), er, ei, mr, mi, ms⟩

def applyMerges : List Box7 → List Nat → Option (List Box7)
  | stk, [] => some stk
  | r :: l :: rest, d :: ds =>
      let p := unsplitBox l d
      if decide (d < 7) && (l == splitLeft p d) && (r == splitRight p d) then
        applyMerges (p :: rest) ds
      else
        none
  | _, _ :: _ => none

def runCover (tIv : Iv) (iHi vLo vHi : Int) : List Box7 → List CellCert → Option (List Box7)
  | stk, [] => some stk
  | stk, c :: rest =>
      if checkLeaf tIv iHi vLo vHi c.box c.rule c.m2Mode c.er c.ei c.mr c.mi then
        match applyMerges (c.box :: stk) c.merges with
        | some stk' => runCover tIv iHi vLo vHi stk' rest
        | none => none
      else
        none

def checkCover (tIv : Iv) (iHi vLo vHi : Int) (cells : List CellCert) : Bool :=
  match runCover tIv iHi vLo vHi [] cells with
  | some [b] => b == unitBox7
  | _ => false

theorem runCover_append (tIv : Iv) (iHi vLo vHi : Int)
    (stk : List Box7) (xs ys : List CellCert) :
    runCover tIv iHi vLo vHi stk (xs ++ ys) =
      match runCover tIv iHi vLo vHi stk xs with
      | some stk' => runCover tIv iHi vLo vHi stk' ys
      | none => none := by
  induction xs generalizing stk with
  | nil => rfl
  | cons c rest ih =>
      simp only [List.cons_append, runCover]
      cases hchk : checkLeaf tIv iHi vLo vHi c.box c.rule c.m2Mode c.er c.ei c.mr c.mi with
      | false => rfl
      | true =>
          simp only [↓reduceIte]
          cases hm : applyMerges (c.box :: stk) c.merges with
          | none => rfl
          | some stk' => exact ih stk'

theorem runCover_append_some {tIv : Iv} {iHi vLo vHi : Int}
    {stk stk1 stk2 : List Box7} {xs ys : List CellCert}
    (h1 : runCover tIv iHi vLo vHi stk xs = some stk1)
    (h2 : runCover tIv iHi vLo vHi stk1 ys = some stk2) :
    runCover tIv iHi vLo vHi stk (xs ++ ys) = some stk2 := by
  rw [runCover_append, h1]; exact h2

structure SlabCert where
  tLoNum : Int
  tHiNum : Int
  iHi : Int
  vLo : Int
  vHi : Int
  vChain : List Int
  cells : List CellCert
  deriving DecidableEq, Repr

def slabPreOk (sl : SlabCert) : Bool :=
  decide (0 ≤ sl.tLoNum ∧ sl.tLoNum ≤ sl.tHiNum) &&
    checkIHi sl.tHiNum sl.iHi &&
    checkVBounds sl.tHiNum sl.iHi sl.vLo sl.vHi sl.vChain &&
    checkOuterArc sl.tLoNum sl.tHiNum sl.iHi sl.vLo sl.vHi

def slabTIv (sl : SlabCert) : Iv :=
  ⟨floorDiv (sl.tLoNum * SC) 1000000, ceilDiv (sl.tHiNum * SC) 1000000⟩

def checkSlab (sl : SlabCert) : Bool :=
  forceIv (slabTIv sl) fun tIv =>
  slabPreOk sl && checkCover tIv sl.iHi sl.vLo sl.vHi sl.cells

def checkStepList (tIv : Iv) (iHi vLo vHi : Int) :
    List Box7 → List (List CellCert × List Box7) → Bool
  | stk, [] => stk == [unitBox7]
  | stk, (cs, nxt) :: rest =>
      match runCover tIv iHi vLo vHi stk cs with
      | some stk' => (stk' == nxt) && checkStepList tIv iHi vLo vHi nxt rest
      | none => false

theorem checkStepList_sound (tIv : Iv) (iHi vLo vHi : Int) :
    ∀ (ps : List (List CellCert × List Box7)) (stk : List Box7),
      checkStepList tIv iHi vLo vHi stk ps = true →
      runCover tIv iHi vLo vHi stk (ps.map Prod.fst).flatten = some [unitBox7]
  | [], stk, h => by
      simp only [List.map_nil, List.flatten_nil, runCover]
      have hst : stk = [unitBox7] := beq_iff_eq.mp h
      rw [hst]
  | (cs, nxt) :: rest, stk, h => by
      simp only [checkStepList] at h
      cases hr : runCover tIv iHi vLo vHi stk cs with
      | none => rw [hr] at h; exact Bool.noConfusion h
      | some stk' =>
          rw [hr] at h
          simp only [Bool.and_eq_true] at h
          have heq : stk' = nxt := beq_iff_eq.mp h.1
          subst heq
          simp only [List.map_cons, List.flatten_cons]
          exact runCover_append_some hr (checkStepList_sound tIv iHi vLo vHi rest stk' h.2)

theorem checkSlab_of_steps (sl : SlabCert) (ps : List (List CellCert × List Box7))
    (hcells : sl.cells = (ps.map Prod.fst).flatten)
    (hpre : slabPreOk sl = true)
    (hcov : checkStepList (slabTIv sl) sl.iHi sl.vLo sl.vHi [] ps = true) :
    checkSlab sl = true := by
  unfold checkSlab
  rw [forceIv_id]
  simp only [Bool.and_eq_true]
  refine ⟨hpre, ?_⟩
  unfold checkCover
  rw [hcells, checkStepList_sound (slabTIv sl) sl.iHi sl.vLo sl.vHi ps [] hcov]
  rfl

def checkContiguous : Int → List SlabCert → Int → Bool
  | cur, [], target => decide (target ≤ cur)
  | cur, sl :: rest, target =>
    decide (sl.tLoNum = cur) && checkSlab sl && checkContiguous sl.tHiNum rest target


def checkStepListTo (tIv : Iv) (iHi vLo vHi : Int) (target : List Box7) :
    List Box7 → List (List CellCert × List Box7) → Bool
  | stk, [] => stk == target
  | stk, (cs, nxt) :: rest =>
      match runCover tIv iHi vLo vHi stk cs with
      | some stk' => (stk' == nxt) && checkStepListTo tIv iHi vLo vHi target nxt rest
      | none => false

theorem checkStepListTo_sound (tIv : Iv) (iHi vLo vHi : Int) (target : List Box7) :
    ∀ (ps : List (List CellCert × List Box7)) (stk : List Box7),
      checkStepListTo tIv iHi vLo vHi target stk ps = true →
      runCover tIv iHi vLo vHi stk (ps.map Prod.fst).flatten = some target
  | [], stk, h => by
      simp only [List.map_nil, List.flatten_nil, runCover]
      have hst : stk = target := beq_iff_eq.mp h
      rw [hst]
  | (cs, nxt) :: rest, stk, h => by
      simp only [checkStepListTo] at h
      cases hr : runCover tIv iHi vLo vHi stk cs with
      | none => rw [hr] at h; exact Bool.noConfusion h
      | some stk' =>
          rw [hr] at h
          simp only [Bool.and_eq_true] at h
          have heq : stk' = nxt := beq_iff_eq.mp h.1
          subst heq
          simp only [List.map_cons, List.flatten_cons]
          exact runCover_append_some hr (checkStepListTo_sound tIv iHi vLo vHi target rest stk' h.2)

theorem checkSlab_of_runCover (sl : SlabCert) (tIv : Iv)
    (htIv : slabTIv sl = tIv)
    (hpre : slabPreOk sl = true)
    (hrun : runCover tIv sl.iHi sl.vLo sl.vHi [] sl.cells = some [unitBox7]) :
    checkSlab sl = true := by
  unfold checkSlab
  rw [htIv, forceIv_id]
  simp only [Bool.and_eq_true]
  refine ⟨hpre, ?_⟩
  unfold checkCover
  rw [hrun]
  rfl

end C42a
