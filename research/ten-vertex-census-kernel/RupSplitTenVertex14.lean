import ThrackleFormula.Spec
namespace Thrackle
def tenVertex14 : Inst := ⟨10, #[(0, 1), (0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 1)], [(0, [0, 1, 3]), (1, [0, 2, 10])]⟩
private def crossesLegs {G : Inst} (P : Pattern G) (r z w e f : Nat) : Bool :=
  G.indep e f && meetsLeg P r e z f && meetsLeg P r f w e

private def bit (b : Bool) : Int := if b then 1 else 0

private theorem termParity {G : Inst} (P : Pattern G) (r z w e f : Nat)
    (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    k2term P r z w e a f b % 2 = bit (crossesLegs P r z w e f) := by
  unfold k2term crossesLegs bit
  split
  · rename_i hc
    have hindep : G.indep e f = true := by simp_all
    have hs : P.sgn e f % 2 = 1 := by
      rcases P.sgn_val e f hindep with hp | hp <;> rw [hp] <;> decide
    rw [Int.mul_emod (a * b), Int.mul_emod a, ha, hb, hs]
    decide
  · rfl

private theorem epsInParity (G : Inst) (e z : Nat) : epsIn G e z % 2 = 1 := by
  unfold epsIn
  split <;> decide

private theorem epsOutParity (G : Inst) (e z : Nat) : epsOut G e z % 2 = 1 := by
  unfold epsOut
  split <;> decide

private theorem bitsParity (a b c d e f : Bool)
    (h : (bit a + bit b + bit c + bit d) % 2 = (bit e - bit f) % 2) :
    (a ^^ b ^^ c ^^ d) = (e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [bit] at h ⊢ <;> omega

private theorem k2Parity {G : Inst} (P : Pattern G) (r z w a b c d : Nat)
    (heq : k2term P r z w a (epsIn G a z) c (epsIn G c w) +
      k2term P r z w a (epsIn G a z) d (epsOut G d w) +
      k2term P r z w b (epsOut G b z) c (epsIn G c w) +
      k2term P r z w b (epsOut G b z) d (epsOut G d w) =
        (if inside P r (a,z) (b,z) (c,w) then 1 else 0) -
        (if inside P r (a,z) (b,z) (d,w) then 1 else 0)) :
    (crossesLegs P r z w a c ^^ crossesLegs P r z w a d ^^
        crossesLegs P r z w b c ^^ crossesLegs P r z w b d) =
      (inside P r (a,z) (b,z) (c,w) ^^ inside P r (a,z) (b,z) (d,w)) := by
  apply bitsParity
  have ac := termParity P r z w a c _ _ (epsInParity G a z) (epsInParity G c w)
  have ad := termParity P r z w a d _ _ (epsInParity G a z) (epsOutParity G d w)
  have bc := termParity P r z w b c _ _ (epsOutParity G b z) (epsInParity G c w)
  have bd := termParity P r z w b d _ _ (epsOutParity G b z) (epsOutParity G d w)
  change _ = ((if inside P r (a,z) (b,z) (c,w) then (1 : Int) else 0) -
    (if inside P r (a,z) (b,z) (d,w) then 1 else 0)) % 2
  omega

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 1 2 = false) (v2 : P.lt 8 0 2 = true) : False := by
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 8 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 8 2 10 = false) (v2 : P.lt 8 0 10 = true) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 2 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 10 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 8 10 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) : False := by
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 9 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = true) : False := by
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 9 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = 1) : False := by
  have h997 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause7 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  have h997 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause8 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  have h998 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 9 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause9 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 0 9 = 1) : False := by
  have h998 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 9 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause10 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 10 = true) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 0 9 = -1) (v3 : P.lt 0 8 9 = false) : False := by
  have h1019 := k2Parity P 0 8 9 8 9 9 10 <|
    h.k2 0 (by decide) 8 9 8 9 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 10 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 8 (by decide)
  have rev2 := P.sgn_anti 0 9 (by decide)
  have rev3 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
  have equation := h1019
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause11 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 1 4 = -1) : False := by
  have h1021 := k2Parity P 1 1 3 0 2 3 4 <|
    h.k2 1 (by decide) 1 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 4 (by decide)
  have equation := h1021
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause12 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 3 = 1) : False := by
  have h1063 := h.k1 2 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 3 (by decide)
  have equation := h1063
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0] at equation

private theorem clause13 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  have h1064 := k2Parity P 2 0 3 0 1 3 4 <|
    h.k2 2 (by decide) 0 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h1064
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause14 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  have h1064 := k2Parity P 2 0 3 0 1 3 4 <|
    h.k2 2 (by decide) 0 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h1064
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause15 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h1065 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1065
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause16 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  have h1065 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1065
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause17 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  have h1065 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1065
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause18 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h1065 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1065
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause19 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause20 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause21 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause22 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause23 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause24 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause25 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause26 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause27 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause28 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause29 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause30 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause31 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause32 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause33 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause34 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1066 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1066
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause35 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause36 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause37 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause38 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause39 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause40 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause41 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause42 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause43 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause44 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause45 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause46 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause47 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause48 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause49 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause50 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1067 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1067
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause51 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause52 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause53 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause54 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause55 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause56 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause57 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause58 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause59 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause60 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause61 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause62 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  have h1068 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h1068
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause63 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  have h1069 := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := h1069
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause64 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  have h1069 := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := h1069
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause65 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  have h1069 := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := h1069
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause66 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  have h1069 := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := h1069
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause67 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  have h1069 := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := h1069
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause68 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  have h1069 := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := h1069
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause69 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  have h1069 := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := h1069
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause70 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 1 2 = false) (v2 : P.sgn 2 9 = -1) : False := by
  have h1070 := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have equation := h1070
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause71 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 9 1 2 = true) (v2 : P.sgn 2 9 = -1) : False := by
  have h1070 := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have equation := h1070
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause72 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 2 3 4 = true) : False := by
  have h1071 := k2Parity P 2 0 3 0 3 3 4 <|
    h.k2 2 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have equation := h1071
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause73 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 2 3 4 = false) : False := by
  have h1071 := k2Parity P 2 0 3 0 3 3 4 <|
    h.k2 2 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have equation := h1071
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause74 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have h1071 := k2Parity P 2 0 3 0 3 3 4 <|
    h.k2 2 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h1071
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause75 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have h1078 := k2Parity P 2 0 3 1 3 3 4 <|
    h.k2 2 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h1078
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause76 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 2 10 = false) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 9 = 1) (v3 : P.lt 2 8 9 = false) : False := by
  have h1105 := k2Parity P 2 8 9 8 9 9 10 <|
    h.k2 2 (by decide) 8 9 8 9 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 2 10 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
  have equation := h1105
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause77 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 2 10 = true) (v1 : P.sgn 2 8 = -1) (v2 : P.sgn 2 9 = 1) (v3 : P.lt 2 8 9 = false) : False := by
  have h1105 := k2Parity P 2 8 9 8 9 9 10 <|
    h.k2 2 (by decide) 8 9 8 9 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 2 10 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
  have equation := h1105
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause78 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 2 10 = true) (v1 : P.sgn 2 8 = -1) (v2 : P.sgn 2 9 = 1) (v3 : P.lt 2 8 9 = true) : False := by
  have h1105 := k2Parity P 2 8 9 8 9 9 10 <|
    h.k2 2 (by decide) 8 9 8 9 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 2 10 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
  have equation := h1105
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause79 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = -1) : False := by
  have h1160 := k2Parity P 4 0 1 0 3 0 2 <|
    h.k2 4 (by decide) 0 1 0 3 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h1160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause80 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.sgn 1 4 = -1) (v2 : P.sgn 0 4 = 1) (v3 : P.lt 4 0 1 = false) (v4 : P.sgn 2 4 = -1) : False := by
  have h1169 := k2Parity P 4 0 1 1 3 0 2 <|
    h.k2 4 (by decide) 0 1 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have equation := h1169
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4] at equation

private theorem clause81 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.sgn 1 4 = 1) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.lt 4 1 2 = true) : False := by
  have h1169 := k2Parity P 4 0 1 1 3 0 2 <|
    h.k2 4 (by decide) 0 1 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have equation := h1169
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause82 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.sgn 1 4 = 1) (v2 : P.sgn 2 4 = -1) : False := by
  have h1172 := k2Parity P 4 0 2 1 3 1 2 <|
    h.k2 4 (by decide) 0 2 1 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h1172
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause83 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 8 = -1) (v1 : P.sgn 8 10 = -1) (v2 : P.sgn 2 8 = -1) (v3 : P.lt 8 0 2 = false) : False := by
  have h1398 := h.k1 8 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 8 10 (by decide)
  have rev2 := P.sgn_anti 2 8 (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have equation := h1398
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause84 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 8 = -1) (v1 : P.sgn 8 10 = 1) (v2 : P.lt 8 0 10 = false) (v3 : P.sgn 2 8 = -1) (v4 : P.lt 8 0 2 = false) (v5 : P.lt 8 2 10 = false) : False := by
  have h1398 := h.k1 8 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 8 10 (by decide)
  have rev2 := P.not_lt 8 0 10 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 8 2 10 (by decide) (by decide) (by decide)
  have equation := h1398
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause85 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.sgn 8 10 = -1) (v2 : P.lt 8 0 10 = false) (v3 : P.sgn 2 8 = -1) : False := by
  have h1398 := h.k1 8 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 8 10 (by decide)
  have rev2 := P.not_lt 8 0 10 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have equation := h1398
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause86 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.sgn 8 10 = -1) (v2 : P.lt 8 0 10 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.lt 8 0 2 = true) : False := by
  have h1398 := h.k1 8 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 8 10 (by decide)
  have rev2 := P.not_lt 8 0 10 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have equation := h1398
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause87 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.sgn 8 10 = -1) (v2 : P.lt 8 0 10 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 8 2 10 = true) : False := by
  have h1398 := h.k1 8 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 8 10 (by decide)
  have rev2 := P.not_lt 8 0 10 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 8 2 10 (by decide) (by decide) (by decide)
  have equation := h1398
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause88 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.sgn 8 10 = 1) (v2 : P.sgn 2 8 = -1) (v3 : P.lt 8 2 10 = false) : False := by
  have h1398 := h.k1 8 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 8 10 (by decide)
  have rev2 := P.sgn_anti 2 8 (by decide)
  have rev3 := P.not_lt 8 2 10 (by decide) (by decide) (by decide)
  have equation := h1398
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause89 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.sgn 8 10 = 1) (v2 : P.sgn 2 8 = 1) (v3 : P.lt 8 0 2 = true) : False := by
  have h1398 := h.k1 8 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 8 10 (by decide)
  have rev2 := P.sgn_anti 2 8 (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have equation := h1398
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause90 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 2 8 = 1) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 8 10 = -1) : False := by
  have h1431 := k2Parity P 8 1 9 0 2 9 10 <|
    h.k2 8 (by decide) 1 9 0 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 8 (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 8 10 (by decide)
  have equation := h1431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause91 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 0 8 9 = true) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 8 10 = -1) (v3 : P.lt 8 0 10 = true) : False := by
  have h1437 := k2Parity P 8 1 9 0 10 9 10 <|
    h.k2 8 (by decide) 1 9 0 10 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 8 (by decide)
  have rev2 := P.sgn_anti 8 10 (by decide)
  have rev3 := P.not_lt 8 0 10 (by decide) (by decide) (by decide)
  have equation := h1437
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause92 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.sgn 2 9 = -1) (v2 : P.lt 9 0 2 = false) : False := by
  have h1460 := h.k1 9 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 2 9 (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := h1460
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause93 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.sgn 2 9 = 1) : False := by
  have h1460 := h.k1 9 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 2 9 (by decide)
  have equation := h1460
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1] at equation

private theorem clause94 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 2 9 = 1) (v2 : P.lt 9 0 2 = true) : False := by
  have h1460 := h.k1 9 (by decide) 1 0 2 10 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 2 9 (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := h1460
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex14,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause95 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 1 4 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1 P h hp v0 v1
  · exact clause11 P h hp v0 v2

private theorem clause96 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 1 4 = -1) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause95 P h hp v0 v1
  · exact clause14 P h v0 hp v2 v3

private theorem clause97 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 1 4 = -1) (v2 : P.sgn 2 3 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause74 P h v0 v2 hp
  · exact clause96 P h v0 v1 v2 hp

private theorem clause98 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 1 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause97 P h v0 v1 hp

private theorem clause99 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause80 P h v0 v2 hp v1 v3
  · exact clause79 P h v0 hp v3

private theorem clause100 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause99 P h v0 hp v3 v4
  · exact clause0 P h hp v1 v2

private theorem clause101 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause100 P h hp v0 v1 v2 v4
  · exact clause72 P h v1 v3 v4 hp

private theorem clause102 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 1 4 = -1) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause13 P h v0 hp v2 v3
  · exact clause101 P h hp v0 v1 v2 v3

private theorem clause103 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause102 P h hp v0 v1 v2
  · exact clause98 P h hp v0

private theorem clause104 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause103 P h v0 hp v1

private theorem clause105 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 4 = 1) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause13 P h v1 hp v4 v5
  · exact clause81 P h v0 v3 v2 v5 hp

private theorem clause106 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 1 4 = 1) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause105 P h v0 v1 hp v2 v3 v4
  · exact clause79 P h v0 hp v4

private theorem clause107 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.sgn 1 4 = 1) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause106 P h v0 hp v1 v2 v3
  · exact clause73 P h hp v2 v3 v0

private theorem clause108 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 1 4 = 1) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause107 P h hp v0 v1 v2
  · exact clause82 P h hp v0 v2

private theorem clause109 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 3 = -1) (v1 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause108 P h hp v0 v1
  · exact clause104 P h hp v1

private theorem clause110 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause109 P h hp v0

private theorem clause111 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause16 P h v0 v2 hp v1 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause112 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause111 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause113 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause19 P h v0 v2 hp v1 v5 v6
  · exact clause112 P h hp v0 v3 v4 v5

private theorem clause114 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause113 P h v0 v1 v2 v3 hp v4 v5
  · exact clause110 P h hp

private theorem clause115 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause114 P h v0 v1 v2 hp v3 v4

private theorem clause116 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause17 P h v1 v2 v0 hp v5 v6
  · exact clause29 P h v2 v4 hp v3 v6 v7

private theorem clause117 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause116 P h hp v0 v1 v2 v3 v5 v6 v7
  · exact clause75 P h hp v4 v5

private theorem clause118 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause117 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v3 v4

private theorem clause119 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause115 P h hp v0 v1 v4 v5
  · exact clause118 P h hp v0 v1 v2 v3 v4 v5

private theorem clause120 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause119 P h v0 v1 v2 hp v3 v4
  · exact clause110 P h hp

private theorem clause121 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause120 P h v0 v1 hp v2 v3

private theorem clause122 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause55 P h v2 v4 hp v3 v6 v7
  · exact clause44 P h v1 v2 v0 hp v5 v6

private theorem clause123 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause47 P h v1 v2 v0 hp v5 v6
  · exact clause62 P h v2 v4 hp v3 v6 v7

private theorem clause124 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause122 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause123 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause125 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause68 P h v2 v4 hp v3 v7 v8
  · exact clause124 P h v0 v1 hp v2 v5 v6 v7

private theorem clause126 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause125 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause71 P h v3 hp v7

private theorem clause127 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause47 P h v1 v2 v0 hp v5 v6
  · exact clause59 P h v2 v4 hp v3 v6 v7

private theorem clause128 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause51 P h v2 v4 hp v3 v6 v7
  · exact clause44 P h v1 v2 v0 hp v5 v6

private theorem clause129 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause128 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause127 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause130 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause129 P h v0 v1 hp v2 v5 v6 v7
  · exact clause65 P h v2 v4 hp v3 v7 v8

private theorem clause131 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause130 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause126 P h v0 v1 hp v3 v4 v5 v6 v7

private theorem clause132 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause131 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause71 P h v2 hp v6

private theorem clause133 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 1 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v1 v2
  · exact clause4 P h hp v0 v1

private theorem clause134 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 1 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause133 P h v0 v1 hp
  · exact clause92 P h hp v2 v1

private theorem clause135 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause70 P h v0 hp v1
  · exact clause134 P h hp v0 v1

private theorem clause136 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 10 = true) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 8 10 = -1) : False := by
  cases hp : P.lt 0 8 9
  · exact clause10 P h v0 v1 v2 hp
  · exact clause91 P h hp v1 v3 v0

private theorem clause137 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 8 10 = -1) : False := by
  cases hp : P.lt 8 0 10
  · exact clause86 P h v1 v4 hp v3 v0
  · exact clause136 P h hp v1 v2 v4

private theorem clause138 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 8 10 (by decide) with hp | hp
  · exact clause89 P h v1 hp v3 v0
  · exact clause137 P h v0 v1 v2 v3 hp

private theorem clause139 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause138 P h v1 hp v4 v5
  · exact clause7 P h v0 v2 v1 v3 hp v4

private theorem clause140 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause2 P h hp v0 v1
  · exact clause139 P h hp v1 v2 v3 v4 v5

private theorem clause141 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause9 P h v2 v3 hp
  · exact clause140 P h v0 v1 v2 v3 hp v4

private theorem clause142 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause64 P h hp v3 v0 v2 v4 v5
  · exact clause141 P h v0 hp v1 v3 v4

private theorem clause143 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause5 P h hp v1 v2
  · exact clause142 P h v0 hp v1 v2 v3 v4

private theorem clause144 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause143 P h v0 hp v1 v2 v3
  · exact clause71 P h v1 hp v3

private theorem clause145 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v2
  · exact clause144 P h v0 hp v1 v2

private theorem clause146 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause52 P h v1 hp v0 v2 v5 v6
  · exact clause69 P h hp v4 v2 v3 v6 v7

private theorem clause147 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause145 P h hp v5 v6
  · exact clause146 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause148 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause147 P h v2 v3 v4 v5 v7 hp v8
  · exact clause132 P h v0 v1 v5 v6 v7 hp v8

private theorem clause149 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause148 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause71 P h v4 hp v7

private theorem clause150 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause43 P h v1 v3 v0 v2 v5 hp
  · exact clause149 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause151 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v5
  · exact clause150 P h v0 v1 v2 v3 hp v4 v5

private theorem clause152 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause65 P h v1 v2 v0 hp v3 v4
  · exact clause71 P h v2 hp v4

private theorem clause153 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause54 P h v1 v3 v0 v2 v5 hp
  · exact clause152 P h v2 v3 v4 hp v6

private theorem clause154 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v5
  · exact clause153 P h v0 v1 v2 v3 hp v4 v5

private theorem clause155 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause69 P h v3 v5 v2 v4 hp v7
  · exact clause56 P h v1 v3 v0 v2 v6 hp

private theorem clause156 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause155 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause71 P h v4 hp v6

private theorem clause157 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause154 P h v0 v1 v2 hp v4 v5
  · exact clause156 P h v0 v1 v2 hp v3 v4 v5

private theorem clause158 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v4
  · exact clause157 P h v0 v1 v2 hp v3 v4

private theorem clause159 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause53 P h v1 hp v0 v2 v5 v6
  · exact clause68 P h hp v4 v2 v3 v6 v7

private theorem clause160 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause145 P h v2 hp v6
  · exact clause159 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause161 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause160 P h v0 v1 hp v2 v3 v4 v5
  · exact clause158 P h v0 v1 hp v4 v5

private theorem clause162 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause161 P h v2 v3 v4 v5 hp v7
  · exact clause44 P h v1 v3 v0 v2 v6 hp

private theorem clause163 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause162 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause71 P h v4 hp v6

private theorem clause164 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause151 P h v0 v1 hp v2 v4 v5
  · exact clause163 P h v0 v1 hp v2 v3 v4 v5

private theorem clause165 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v4
  · exact clause164 P h v0 v1 v2 hp v3 v4

private theorem clause166 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause57 P h v2 v4 hp v3 v6 v7
  · exact clause48 P h v1 v2 v0 hp v5 v6

private theorem clause167 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause166 P h v0 v1 v2 v3 hp v6 v7 v8
  · exact clause68 P h hp v5 v3 v4 v8 v9

private theorem clause168 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause167 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause132 P h v0 v1 v5 v6 hp v7 v8

private theorem clause169 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause168 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause71 P h v4 hp v7

private theorem clause170 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause165 P h v0 v1 hp v4 v6
  · exact clause169 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause171 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause145 P h v2 hp v5
  · exact clause170 P h v0 v1 v2 v3 v4 hp v5

private theorem clause172 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v4
  · exact clause171 P h v0 v1 v2 hp v3 v4

private theorem clause173 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause61 P h v2 v4 hp v3 v6 v7
  · exact clause48 P h v1 v2 v0 hp v5 v6

private theorem clause174 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause65 P h hp v5 v3 v4 v8 v9
  · exact clause173 P h v0 v1 v2 v3 hp v6 v7 v8

private theorem clause175 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause174 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause132 P h v0 v1 v5 v6 hp v7 v8

private theorem clause176 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause175 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause71 P h v4 hp v7

private theorem clause177 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause172 P h v0 v1 hp v4 v6
  · exact clause176 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause178 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause165 P h v0 v1 hp v3 v5
  · exact clause177 P h v0 v1 hp v2 v3 v4 v5

private theorem clause179 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v4
  · exact clause178 P h v0 v1 hp v2 v3 v4

private theorem clause180 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause58 P h v3 v5 v2 v4 hp v7
  · exact clause47 P h v1 v3 v0 v2 v6 hp

private theorem clause181 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause48 P h v1 v3 v0 v2 v6 hp
  · exact clause60 P h v3 v5 v2 v4 hp v7

private theorem clause182 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause180 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause181 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause183 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause182 P h v0 v1 v2 v3 hp v6 v7
  · exact clause69 P h hp v5 v3 v4 v7 v8

private theorem clause184 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause183 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause71 P h v4 hp v7

private theorem clause185 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause184 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause179 P h v0 v1 v5 hp v6

private theorem clause186 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause172 P h v0 v1 hp v4 v5
  · exact clause185 P h v0 v1 v2 hp v3 v4 v5

private theorem clause187 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause165 P h v0 v1 hp v3 v4
  · exact clause186 P h v0 v1 hp v2 v3 v4

private theorem clause188 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v3
  · exact clause187 P h v0 v1 hp v2 v3

private theorem clause189 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause15 P h v0 v2 hp v1 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause190 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause189 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause191 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause190 P h v0 v1 v4 v5 hp
  · exact clause23 P h v1 v3 v0 v2 hp v6

private theorem clause192 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause191 P h v0 v1 v2 v3 v4 hp v5
  · exact clause110 P h hp

private theorem clause193 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause192 P h v0 v1 v2 v3 hp v4

private theorem clause194 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 6 1 2 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause31 P h v3 v5 v2 v4 hp v7
  · exact clause17 P h v1 v3 v0 v2 v6 hp

private theorem clause195 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause194 P h hp v0 v1 v2 v3 v4 v6 v7
  · exact clause75 P h hp v5 v6

private theorem clause196 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause195 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v4 v5

private theorem clause197 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause193 P h v0 hp v1 v2 v5
  · exact clause196 P h v0 hp v1 v2 v3 v4 v5

private theorem clause198 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause197 P h v0 v1 v2 v3 hp v4
  · exact clause110 P h hp

private theorem clause199 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause198 P h v0 v1 v2 hp v3

private theorem clause200 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause25 P h hp v4 v2 v3 v6 v7
  · exact clause18 P h v1 hp v0 v2 v5 v6

private theorem clause201 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause200 P h hp v0 v1 v2 v3 v5 v6 v7
  · exact clause75 P h hp v4 v5

private theorem clause202 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause201 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v3 v4

private theorem clause203 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause199 P h hp v0 v1 v5
  · exact clause202 P h hp v0 v1 v2 v3 v4 v5

private theorem clause204 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause203 P h v0 v1 v2 hp v3 v4
  · exact clause110 P h hp

private theorem clause205 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause204 P h v0 v1 hp v2 v3

private theorem clause206 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause16 P h v1 hp v0 v2 v5 v6
  · exact clause33 P h hp v4 v2 v3 v6 v7

private theorem clause207 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause205 P h v3 v4 hp v6
  · exact clause206 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause208 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause199 P h hp v2 v3 v5
  · exact clause207 P h v0 v1 hp v2 v3 v4 v5

private theorem clause209 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause208 P h hp v0 v1 v2 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause210 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause209 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause211 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause210 P h v0 v1 v2 v3 hp
  · exact clause188 P h v0 v1 hp v4

private theorem clause212 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause211 P h v0 v1 v2 hp v3
  · exact clause110 P h hp

private theorem clause213 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause212 P h v0 v1 hp v2

private theorem clause214 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause50 P h v1 v3 v0 v2 v6 hp
  · exact clause60 P h v3 v5 v2 v4 hp v7

private theorem clause215 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause58 P h v3 v5 v2 v4 hp v7
  · exact clause49 P h v1 v3 v0 v2 v6 hp

private theorem clause216 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause215 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause214 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause217 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause52 P h v2 v4 hp v3 v6 v7
  · exact clause46 P h v1 v2 v0 hp v5 v6

private theorem clause218 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause217 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause216 P h v0 v1 hp v2 v3 v4 v6

private theorem clause219 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause45 P h v1 v2 v0 hp v5 v6
  · exact clause54 P h v2 v4 hp v3 v6 v7

private theorem clause220 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause219 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause218 P h v0 v1 v3 v4 v5 hp v6

private theorem clause221 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause220 P h v0 v1 hp v2 v3 v4 v5
  · exact clause216 P h v0 v1 hp v2 v3 v4 v5

private theorem clause222 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause221 P h v0 v1 v2 hp v5 v6
  · exact clause69 P h hp v4 v2 v3 v6 v7

private theorem clause223 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause222 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause71 P h v3 hp v6

private theorem clause224 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause145 P h hp v4 v5
  · exact clause223 P h v0 v1 hp v2 v3 v4 v5

private theorem clause225 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause213 P h hp v0 v4
  · exact clause224 P h hp v0 v1 v2 v3 v4

private theorem clause226 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v3
  · exact clause225 P h v0 hp v1 v2 v3

private theorem clause227 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause45 P h v1 v3 v0 v2 v6 hp
  · exact clause55 P h v3 v5 v2 v4 hp v7

private theorem clause228 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause61 P h v3 v5 v2 v4 hp v7
  · exact clause49 P h v1 v3 v0 v2 v6 hp

private theorem clause229 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause227 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause228 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause230 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause50 P h v1 v3 v0 v2 v6 hp
  · exact clause62 P h v3 v5 v2 v4 hp v7

private theorem clause231 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause229 P h v0 v1 hp v3 v4 v5 v6
  · exact clause230 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause232 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause56 P h v3 v5 v2 v4 hp v7
  · exact clause46 P h v1 v3 v0 v2 v6 hp

private theorem clause233 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause232 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause231 P h v0 v1 hp v3 v4 v5 v6

private theorem clause234 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause229 P h v0 v1 hp v2 v3 v4 v5
  · exact clause233 P h v0 v1 hp v2 v3 v4 v5

private theorem clause235 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause65 P h hp v4 v2 v3 v6 v7
  · exact clause234 P h v0 v1 v2 hp v5 v6

private theorem clause236 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause235 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause71 P h v3 hp v6

private theorem clause237 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause226 P h v1 v4 hp v5
  · exact clause236 P h v0 v1 v2 v3 v4 hp v5

private theorem clause238 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 8 1 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause213 P h hp v0 v4
  · exact clause237 P h hp v0 v1 v2 v3 v4

private theorem clause239 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 8 1 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v3
  · exact clause238 P h v0 v1 hp v2 v3

private theorem clause240 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause53 P h v3 v5 v2 v4 hp v7
  · exact clause46 P h v1 v3 v0 v2 v6 hp

private theorem clause241 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause50 P h v1 v3 v0 v2 v6 hp
  · exact clause59 P h v3 v5 v2 v4 hp v7

private theorem clause242 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause240 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause241 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause243 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause57 P h v3 v5 v2 v4 hp v7
  · exact clause49 P h v1 v3 v0 v2 v6 hp

private theorem clause244 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause243 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause242 P h v0 v1 hp v3 v4 v5 v6

private theorem clause245 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause45 P h v1 v3 v0 v2 v6 hp
  · exact clause51 P h v3 v5 v2 v4 hp v7

private theorem clause246 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause245 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause244 P h v0 v1 hp v3 v4 v5 v6

private theorem clause247 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause246 P h v0 v1 hp v2 v3 v4 v5
  · exact clause242 P h v0 v1 hp v2 v3 v4 v5

private theorem clause248 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause247 P h v0 v1 v2 hp v5 v6
  · exact clause68 P h hp v4 v2 v3 v6 v7

private theorem clause249 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause248 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause71 P h v3 hp v6

private theorem clause250 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause249 P h v0 v1 hp v2 v3 v4 v5
  · exact clause239 P h v1 hp v3 v5

private theorem clause251 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause226 P h v1 v3 hp v4
  · exact clause250 P h v0 v1 v2 v3 hp v4

private theorem clause252 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause213 P h hp v0 v3
  · exact clause251 P h hp v0 v1 v2 v3

private theorem clause253 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v2
  · exact clause252 P h v0 hp v1 v2

private theorem clause254 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause16 P h v0 v2 hp v1 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause255 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause254 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause256 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause24 P h v0 v2 hp v1 v5 v6
  · exact clause255 P h hp v0 v3 v4 v5

private theorem clause257 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause256 P h v0 v1 v2 v3 hp v4 v5
  · exact clause110 P h hp

private theorem clause258 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause257 P h v0 v1 v2 hp v3 v4

private theorem clause259 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause17 P h v1 v2 v0 hp v5 v6
  · exact clause34 P h v2 v4 hp v3 v6 v7

private theorem clause260 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause259 P h hp v0 v1 v2 v3 v5 v6 v7
  · exact clause75 P h hp v4 v5

private theorem clause261 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause260 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v3 v4

private theorem clause262 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause258 P h hp v0 v1 v4 v5
  · exact clause261 P h hp v0 v1 v2 v3 v4 v5

private theorem clause263 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause262 P h v0 v1 v2 hp v3 v4
  · exact clause110 P h hp

private theorem clause264 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause263 P h v0 v1 hp v2 v3

private theorem clause265 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause15 P h v1 hp v0 v2 v5 v6
  · exact clause32 P h hp v4 v2 v3 v6 v7

private theorem clause266 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause265 P h hp v0 v1 v2 v3 v5 v6 v7
  · exact clause75 P h hp v4 v5

private theorem clause267 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause266 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v3 v4

private theorem clause268 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause267 P h v0 v1 v2 v3 v4 hp v5
  · exact clause264 P h v1 v2 hp v5

private theorem clause269 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause268 P h v0 v1 v2 v3 hp v4
  · exact clause110 P h hp

private theorem clause270 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause269 P h v0 v1 v2 hp v3

private theorem clause271 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause26 P h hp v4 v2 v3 v6 v7
  · exact clause18 P h v1 hp v0 v2 v5 v6

private theorem clause272 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause270 P h hp v2 v3 v6
  · exact clause271 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause273 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause272 P h v0 v1 v2 v3 v4 hp v5
  · exact clause264 P h v2 v3 hp v5

private theorem clause274 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause273 P h hp v0 v1 v2 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause275 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause274 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause276 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause253 P h v1 hp v4
  · exact clause275 P h v0 v1 v2 v3 hp

private theorem clause277 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause213 P h hp v0 v3
  · exact clause276 P h hp v0 v1 v2 v3

private theorem clause278 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause277 P h v0 v1 hp v2
  · exact clause110 P h hp

private theorem clause279 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause278 P h v0 hp v1

private theorem clause280 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause37 P h v1 v3 v0 v2 v6 hp
  · exact clause51 P h v3 v5 v2 v4 hp v7

private theorem clause281 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause57 P h v3 v5 v2 v4 hp v7
  · exact clause41 P h v1 v3 v0 v2 v6 hp

private theorem clause282 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause280 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause281 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause283 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause42 P h v1 v3 v0 v2 v6 hp
  · exact clause59 P h v3 v5 v2 v4 hp v7

private theorem clause284 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause282 P h v0 v1 hp v3 v4 v5 v6
  · exact clause283 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause285 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause53 P h v3 v5 v2 v4 hp v7
  · exact clause38 P h v1 v3 v0 v2 v6 hp

private theorem clause286 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause285 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause284 P h v0 v1 hp v3 v4 v5 v6

private theorem clause287 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause282 P h v0 v1 hp v2 v3 v4 v5
  · exact clause286 P h v0 v1 hp v2 v3 v4 v5

private theorem clause288 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause287 P h v0 v1 v2 hp v5 v6
  · exact clause68 P h hp v4 v2 v3 v6 v7

private theorem clause289 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause288 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause71 P h v3 hp v6

private theorem clause290 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 8 1 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause289 P h v0 hp v1 v2 v3 v4 v5
  · exact clause279 P h hp v5

private theorem clause291 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 8 1 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause145 P h v1 hp v4
  · exact clause290 P h v0 v1 v2 v3 hp v4

private theorem clause292 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 8 1 2 = false) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v3
  · exact clause291 P h v0 v1 hp v2 v3

private theorem clause293 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause158 P h v2 v3 v4 hp v6
  · exact clause38 P h v1 v3 v0 v2 v5 hp

private theorem clause294 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause292 P h v0 hp v4 v5
  · exact clause293 P h v0 v1 v2 v3 hp v4 v5

private theorem clause295 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause294 P h v0 hp v1 v2 v3 v4
  · exact clause279 P h hp v4

private theorem clause296 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause65 P h hp v4 v2 v3 v6 v7
  · exact clause62 P h v1 hp v0 v2 v5 v6

private theorem clause297 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 9 1 2 = false) (v6 : P.lt 9 0 2 = true) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause42 P h v1 v3 v0 v2 v7 hp
  · exact clause296 P h v2 v3 v4 v5 v6 hp v8 v9

private theorem clause298 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause297 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause71 P h v5 hp v8

private theorem clause299 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause295 P h v0 v2 hp v5 v7
  · exact clause298 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause300 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause292 P h v0 hp v4 v6
  · exact clause299 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause301 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause300 P h v0 hp v1 v2 v3 v4 v5
  · exact clause279 P h hp v5

private theorem clause302 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v4
  · exact clause301 P h v0 v1 hp v2 v3 v4

private theorem clause303 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause61 P h v3 v5 v2 v4 hp v7
  · exact clause41 P h v1 v3 v0 v2 v6 hp

private theorem clause304 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause37 P h v1 v3 v0 v2 v6 hp
  · exact clause55 P h v3 v5 v2 v4 hp v7

private theorem clause305 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause304 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause303 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause306 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause65 P h hp v5 v3 v4 v7 v8
  · exact clause305 P h v0 v1 v2 v3 hp v6 v7

private theorem clause307 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause306 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause71 P h v4 hp v7

private theorem clause308 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause307 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause302 P h v0 hp v4 v5 v6

private theorem clause309 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause292 P h v0 hp v3 v5
  · exact clause308 P h v0 v1 hp v2 v3 v4 v5

private theorem clause310 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause309 P h v0 hp v1 v2 v3 v4
  · exact clause279 P h hp v4

private theorem clause311 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v3
  · exact clause310 P h v0 hp v1 v2 v3

private theorem clause312 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause37 P h v1 v3 v0 v2 v6 hp
  · exact clause52 P h v3 v5 v2 v4 hp v7

private theorem clause313 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause58 P h v3 v5 v2 v4 hp v7
  · exact clause41 P h v1 v3 v0 v2 v6 hp

private theorem clause314 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause312 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause313 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause315 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause42 P h v1 v3 v0 v2 v6 hp
  · exact clause60 P h v3 v5 v2 v4 hp v7

private theorem clause316 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause295 P h v0 v2 hp v5 v7
  · exact clause315 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause317 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause314 P h v0 v1 hp v2 v3 v4 v5
  · exact clause316 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause318 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause317 P h v0 v1 v2 hp v5 v6 v7
  · exact clause69 P h hp v4 v2 v3 v6 v7

private theorem clause319 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause318 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause71 P h v3 hp v6

private theorem clause320 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause319 P h v0 v1 v2 v3 v4 hp v5
  · exact clause311 P h v0 v4 hp v5

private theorem clause321 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause292 P h v0 hp v3 v4
  · exact clause320 P h v0 v1 hp v2 v3 v4

private theorem clause322 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause321 P h v0 hp v1 v2 v3
  · exact clause279 P h hp v3

private theorem clause323 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v2
  · exact clause322 P h v0 hp v1 v2

private theorem clause324 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause69 P h v1 v2 v0 hp v3 v4
  · exact clause71 P h v2 hp v4

private theorem clause325 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause60 P h v1 hp v0 v2 v4 v5
  · exact clause324 P h v2 hp v3 v5 v6

private theorem clause326 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v5
  · exact clause325 P h v0 v1 v2 hp v3 v4 v5

private theorem clause327 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause65 P h hp v4 v2 v3 v6 v7
  · exact clause62 P h v1 hp v0 v2 v5 v6

private theorem clause328 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause327 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause71 P h v3 hp v6

private theorem clause329 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause326 P h v0 v1 v2 v4 hp v5
  · exact clause328 P h v0 v1 v2 v3 v4 hp v5

private theorem clause330 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v4
  · exact clause329 P h v0 v1 v2 hp v3 v4

private theorem clause331 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause21 P h hp v4 v2 v3 v6 v7
  · exact clause18 P h v1 hp v0 v2 v5 v6

private theorem clause332 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause331 P h hp v0 v1 v2 v3 v5 v6 v7
  · exact clause75 P h hp v4 v5

private theorem clause333 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause332 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v3 v4

private theorem clause334 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause333 P h v0 v1 v2 v3 v4 hp v5
  · exact clause121 P h v1 v2 hp v5

private theorem clause335 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause334 P h v0 v1 v2 v3 hp v4
  · exact clause110 P h hp

private theorem clause336 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause335 P h v0 v1 v2 hp v3

private theorem clause337 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause15 P h v1 hp v0 v2 v5 v6
  · exact clause27 P h hp v4 v2 v3 v6 v7

private theorem clause338 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause337 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause336 P h hp v2 v3 v6

private theorem clause339 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause338 P h v0 v1 v2 v3 v4 hp v5
  · exact clause121 P h v2 v3 hp v5

private theorem clause340 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause339 P h hp v0 v1 v2 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause341 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause340 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause342 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause341 P h hp v0 v1 v2 v3
  · exact clause323 P h hp v3 v4

private theorem clause343 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 3 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause342 P h hp v0 v1 v2 v3
  · exact clause279 P h hp v3

private theorem clause344 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 3 = -1) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause343 P h v0 hp v1 v2
  · exact clause110 P h hp

private theorem clause345 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 6 = -1) (v1 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause344 P h hp v0 v1

private theorem clause346 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause40 P h v1 v3 v0 v2 v5 hp
  · exact clause330 P h v2 v3 v4 hp v6

private theorem clause347 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause346 P h v0 v1 v2 v3 v4 hp v5
  · exact clause345 P h hp v5

private theorem clause348 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause347 P h v0 hp v1 v2 v3 v4
  · exact clause279 P h hp v4

private theorem clause349 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause158 P h v2 v3 v4 hp v6
  · exact clause36 P h v1 v3 v0 v2 v5 hp

private theorem clause350 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause349 P h v0 v1 v2 hp v3 v4 v5
  · exact clause348 P h v0 v2 hp v3 v5

private theorem clause351 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause350 P h v0 v1 v2 v3 hp v4
  · exact clause345 P h hp v4

private theorem clause352 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause351 P h v0 hp v1 v2 v3
  · exact clause279 P h hp v3

private theorem clause353 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause65 P h v1 v2 v0 hp v3 v4
  · exact clause71 P h v2 hp v4

private theorem clause354 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause353 P h v2 hp v3 v5 v6
  · exact clause55 P h v1 hp v0 v2 v4 v5

private theorem clause355 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v5
  · exact clause354 P h v0 v1 v2 hp v3 v4 v5

private theorem clause356 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause52 P h v1 hp v0 v2 v5 v6
  · exact clause69 P h hp v4 v2 v3 v6 v7

private theorem clause357 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause356 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause355 P h v0 v1 v2 v5 hp v6

private theorem clause358 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause357 P h v2 hp v3 v4 v5 v7 v8
  · exact clause39 P h v1 hp v0 v2 v6 v7

private theorem clause359 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause358 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause71 P h v4 hp v7

private theorem clause360 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause359 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause352 P h v0 hp v2 v6

private theorem clause361 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause360 P h v0 v1 v2 v3 hp v4 v5
  · exact clause345 P h hp v5

private theorem clause362 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 8 1 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause361 P h v0 hp v1 v2 v3 v4
  · exact clause279 P h hp v4

private theorem clause363 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 8 1 2 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v3
  · exact clause362 P h v0 v1 hp v2 v3

private theorem clause364 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause69 P h v1 v2 v0 hp v3 v4
  · exact clause71 P h v2 hp v4

private theorem clause365 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause58 P h v1 hp v0 v2 v4 v5
  · exact clause364 P h v2 hp v3 v5 v6

private theorem clause366 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v5
  · exact clause365 P h v0 v1 v2 hp v3 v4 v5

private theorem clause367 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause65 P h hp v4 v2 v3 v6 v7
  · exact clause61 P h v1 hp v0 v2 v5 v6

private theorem clause368 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause366 P h v0 v1 v2 v5 hp v6
  · exact clause367 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause369 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause35 P h v1 hp v0 v2 v6 v7
  · exact clause368 P h v2 hp v3 v4 v5 v7 v8

private theorem clause370 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause369 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause71 P h v4 hp v7

private theorem clause371 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause370 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause363 P h v0 v3 hp v6

private theorem clause372 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause371 P h v0 v1 hp v2 v3 v4 v5
  · exact clause352 P h v0 hp v2 v5

private theorem clause373 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause372 P h v0 v1 v2 v3 hp v4
  · exact clause345 P h hp v4

private theorem clause374 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 8 1 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause373 P h v0 hp v1 v2 v3
  · exact clause279 P h hp v3

private theorem clause375 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 8 1 2 = true) (v2 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v2
  · exact clause374 P h v0 v1 hp v2

private theorem clause376 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause35 P h v1 hp v0 v2 v5 v6
  · exact clause57 P h hp v4 v2 v3 v6 v7

private theorem clause377 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause53 P h hp v4 v2 v3 v6 v7
  · exact clause40 P h v1 hp v0 v2 v5 v6

private theorem clause378 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause376 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause377 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause379 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause36 P h v1 hp v0 v2 v5 v6
  · exact clause59 P h hp v4 v2 v3 v6 v7

private theorem clause380 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause378 P h v0 v1 v3 v4 v5 hp v6
  · exact clause379 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause381 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause51 P h hp v4 v2 v3 v6 v7
  · exact clause39 P h v1 hp v0 v2 v5 v6

private theorem clause382 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause381 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause380 P h v0 v1 hp v2 v3 v4 v6

private theorem clause383 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause378 P h v0 v1 v2 v3 v4 hp v5
  · exact clause382 P h v0 v1 v2 v3 v4 hp v5

private theorem clause384 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause383 P h v0 v1 v2 hp v5 v6
  · exact clause68 P h hp v4 v2 v3 v6 v7

private theorem clause385 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause145 P h v2 hp v6
  · exact clause384 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause386 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause385 P h v0 v1 v2 hp v3 v4 v5
  · exact clause71 P h v3 hp v5

private theorem clause387 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause386 P h v0 v1 hp v2 v3 v4
  · exact clause375 P h v0 hp v4

private theorem clause388 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause387 P h v0 v1 v2 hp v3
  · exact clause345 P h hp v3

private theorem clause389 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause388 P h v0 hp v1 v2
  · exact clause213 P h v0 hp v2

private theorem clause390 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause135 P h hp v1
  · exact clause389 P h v0 hp v1

private theorem clause391 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause17 P h v0 v2 hp v1 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause392 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause391 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause393 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause28 P h v1 v3 v0 v2 hp v6
  · exact clause392 P h v0 v1 v4 v5 hp

private theorem clause394 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause393 P h v0 v1 v2 v3 v4 hp v5
  · exact clause110 P h hp

private theorem clause395 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause394 P h v0 v1 v2 v3 hp v4

private theorem clause396 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 6 1 2 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause15 P h v1 v3 v0 v2 v6 hp
  · exact clause20 P h v3 v5 v2 v4 hp v7

private theorem clause397 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause396 P h hp v0 v1 v2 v3 v4 v6 v7
  · exact clause75 P h hp v5 v6

private theorem clause398 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause397 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v4 v5

private theorem clause399 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause398 P h v0 hp v1 v2 v3 v4 v5
  · exact clause395 P h v0 hp v1 v2 v5

private theorem clause400 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause399 P h v0 v1 v2 v3 hp v4
  · exact clause110 P h hp

private theorem clause401 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause400 P h v0 v1 v2 hp v3

private theorem clause402 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause16 P h v1 hp v0 v2 v5 v6
  · exact clause30 P h hp v4 v2 v3 v6 v7

private theorem clause403 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause402 P h hp v0 v1 v2 v3 v5 v6 v7
  · exact clause75 P h hp v4 v5

private theorem clause404 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause403 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v3 v4

private theorem clause405 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause401 P h hp v0 v1 v5
  · exact clause404 P h hp v0 v1 v2 v3 v4 v5

private theorem clause406 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause405 P h v0 v1 v2 hp v3 v4
  · exact clause110 P h hp

private theorem clause407 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause406 P h v0 v1 hp v2 v3

private theorem clause408 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause22 P h hp v4 v2 v3 v6 v7
  · exact clause18 P h v1 hp v0 v2 v5 v6

private theorem clause409 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause408 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause407 P h v3 v4 hp v6

private theorem clause410 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause401 P h hp v2 v3 v5
  · exact clause409 P h v0 v1 hp v2 v3 v4 v5

private theorem clause411 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause410 P h hp v0 v1 v2 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause412 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause411 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause413 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause390 P h hp v4
  · exact clause412 P h hp v0 v1 v2 v3

private theorem clause414 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause413 P h v0 v1 v2 hp v3
  · exact clause345 P h hp v3

private theorem clause415 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 3 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause414 P h hp v0 v1 v2
  · exact clause279 P h hp v2

private theorem clause416 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 3 = -1) (v1 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause415 P h v0 hp v1
  · exact clause110 P h hp

private theorem clause417 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause416 P h hp v0

private theorem clause418 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause22 P h hp v4 v2 v3 v6 v7
  · exact clause18 P h v1 hp v0 v2 v5 v6

private theorem clause419 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause418 P h hp v0 v1 v2 v3 v5 v6 v7
  · exact clause75 P h hp v4 v5

private theorem clause420 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause419 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause74 P h hp v3 v4

private theorem clause421 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause420 P h v0 v1 v2 v3 v4 hp v5
  · exact clause407 P h v1 v2 hp v5

private theorem clause422 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause401 P h hp v0 v1 v4
  · exact clause421 P h hp v0 v1 v2 v3 v4

private theorem clause423 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause422 P h v0 v1 v2 hp v3
  · exact clause110 P h hp

private theorem clause424 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause423 P h v0 v1 hp v2

private theorem clause425 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause426 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v2 v3
  · exact clause425 P h v0 v1 hp v2 v4 v5

private theorem clause427 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause426 P h v0 v1 hp v2 v3 v4
  · exact clause94 P h v2 v4 hp

private theorem clause428 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause282 P h v0 v1 v2 v3 hp v5 v6
  · exact clause427 P h v3 hp v4 v6 v7

private theorem clause429 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause428 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause93 P h hp v6

private theorem clause430 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause424 P h v0 v1 hp
  · exact clause429 P h v0 v1 v2 v3 hp v4 v5

private theorem clause431 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause430 P h v0 v1 v2 v3 v4 hp
  · exact clause417 P h hp

private theorem clause432 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 0 8 9 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 8 2 10 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) (v6 : P.sgn 8 10 = -1) : False := by
  cases hp : P.lt 2 8 9
  · exact clause76 P h v2 v4 v5 hp
  · exact clause90 P h v0 hp v3 v4 v1 v6

private theorem clause433 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 8 0 10 = true) (v2 : P.lt 8 2 10 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) (v6 : P.sgn 8 10 = -1) : False := by
  cases hp : P.lt 0 8 9
  · exact clause432 P h hp v0 v2 v3 v4 v5 v6
  · exact clause91 P h hp v3 v6 v1

private theorem clause434 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 8 0 10 = true) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 9 = 1) (v5 : P.sgn 8 10 = -1) : False := by
  cases hp : P.lt 8 2 10
  · exact clause433 P h v0 v1 hp v2 v3 v4 v5
  · exact clause87 P h v2 v5 v1 v3 v0 hp

private theorem clause435 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 9 = 1) (v4 : P.sgn 8 10 = -1) : False := by
  cases hp : P.lt 8 0 10
  · exact clause86 P h v1 v4 hp v2 v0
  · exact clause434 P h v0 hp v1 v2 v3 v4

private theorem clause436 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 8 10 (by decide) with hp | hp
  · exact clause89 P h v1 hp v2 v0
  · exact clause435 P h v0 v1 v2 v3 hp

private theorem clause437 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause436 P h v1 hp v5 v6
  · exact clause6 P h v0 v2 v1 v3 hp v4

private theorem clause438 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause2 P h hp v0 v1
  · exact clause437 P h hp v1 v2 v3 v4 v5 v6

private theorem clause439 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause63 P h hp v3 v0 v2 v5 v6
  · exact clause438 P h v0 hp v1 v3 v4 v5 v6

private theorem clause440 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause439 P h v0 v1 hp v2 v3 v4 v5
  · exact clause4 P h v1 hp v2

private theorem clause441 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v1 v2
  · exact clause440 P h v0 hp v1 v2 v3 v4

private theorem clause442 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause441 P h v0 hp v1 v2 v3
  · exact clause94 P h v1 v3 hp

private theorem clause443 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause442 P h v0 hp v1 v2
  · exact clause93 P h hp v2

private theorem clause444 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause443 P h v0 v1 hp
  · exact clause417 P h hp

private theorem clause445 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause446 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause59 P h v1 hp v0 v2 v5 v6
  · exact clause445 P h v2 hp v3 v4 v6 v7

private theorem clause447 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v3 v4
  · exact clause446 P h v0 v1 v2 hp v3 v5 v6 v7

private theorem clause448 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause38 P h v1 hp v0 v2 v6 v7
  · exact clause447 P h v2 hp v3 v4 v5 v7 v8 v9

private theorem clause449 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause448 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8
  · exact clause94 P h v4 v8 hp

private theorem clause450 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause431 P h v0 v1 hp v2 v6
  · exact clause449 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause451 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause450 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause93 P h hp v6

private theorem clause452 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause424 P h v0 v1 hp
  · exact clause451 P h v0 v1 v2 hp v3 v4 v5

private theorem clause453 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause444 P h v2 hp
  · exact clause452 P h v0 v1 v2 v3 hp v4

private theorem clause454 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause453 P h v0 v1 v2 v3 hp
  · exact clause417 P h hp

private theorem clause455 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 2 10 = true) (v1 : P.sgn 2 8 = -1) (v2 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 2 8 9
  · exact clause77 P h v0 v1 v2 hp
  · exact clause78 P h v0 v1 v2 hp

private theorem clause456 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 2 10 = true) (v1 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause455 P h v0 v1 hp
  · exact clause417 P h hp

private theorem clause457 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 8 2 10 = false) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 8 10 = -1) : False := by
  cases hp : P.lt 8 0 10
  · exact clause85 P h v2 v4 hp v3
  · exact clause3 P h v0 v1 hp

private theorem clause458 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 8 2 10 = false) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 8 10 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause457 P h v0 v1 hp v2 v3
  · exact clause83 P h hp v3 v2 v0

private theorem clause459 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.sgn 2 8 = -1) (v2 : P.sgn 8 10 = -1) : False := by
  cases hp : P.lt 8 2 10
  · exact clause458 P h v0 hp v1 v2
  · exact clause456 P h hp v1

private theorem clause460 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 8 0 10 = false) (v2 : P.lt 8 2 10 = false) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 8 10 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause88 P h hp v4 v3 v2
  · exact clause84 P h hp v4 v1 v3 v0 v2

private theorem clause461 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 8 2 10 = false) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 8 10 = 1) : False := by
  cases hp : P.lt 8 0 10
  · exact clause460 P h v0 hp v1 v2 v3
  · exact clause3 P h v0 v1 hp

private theorem clause462 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 8 2 10 = false) (v2 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 8 10 (by decide) with hp | hp
  · exact clause461 P h v0 v1 v2 hp
  · exact clause459 P h v0 v2 hp

private theorem clause463 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 2 10
  · exact clause462 P h v0 hp v1
  · exact clause456 P h hp v1

private theorem clause464 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause38 P h v1 hp v0 v2 v5 v6
  · exact clause62 P h hp v4 v2 v3 v6 v7

private theorem clause465 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause454 P h v0 v1 hp v5
  · exact clause464 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause466 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause424 P h v0 v1 hp
  · exact clause465 P h v0 v1 v2 v3 hp v4 v5

private theorem clause467 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v4
  · exact clause466 P h v0 v1 v2 hp v3 v4

private theorem clause468 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause55 P h hp v4 v2 v3 v6 v7
  · exact clause41 P h v1 hp v0 v2 v5 v6

private theorem clause469 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause468 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause467 P h v0 v1 hp v5 v6

private theorem clause470 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause454 P h v0 v1 hp v4
  · exact clause469 P h v0 v1 hp v2 v3 v4 v5

private theorem clause471 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause424 P h v0 v1 hp
  · exact clause470 P h v0 v1 v2 hp v3 v4

private theorem clause472 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v3
  · exact clause471 P h v0 v1 hp v2 v3

private theorem clause473 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause38 P h v1 hp v0 v2 v5 v6
  · exact clause60 P h hp v4 v2 v3 v6 v7

private theorem clause474 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause314 P h v0 v1 hp v2 v3 v4 v6
  · exact clause473 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause475 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause474 P h v0 v1 v2 hp v5 v6 v7
  · exact clause67 P h hp v4 v2 v3 v7 v8

private theorem clause476 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause475 P h v0 v1 v2 hp v4 v5 v6 v7 v8
  · exact clause4 P h v3 hp v4

private theorem clause477 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v3 v4
  · exact clause476 P h v0 v1 v2 hp v3 v5 v6 v7 v8

private theorem clause478 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause477 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause94 P h v3 v7 hp

private theorem clause479 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause478 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause93 P h hp v6

private theorem clause480 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause479 P h v0 v1 v2 v3 v4 hp v5
  · exact clause472 P h v0 v1 v4 hp

private theorem clause481 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause454 P h v0 v1 hp v3
  · exact clause480 P h v0 v1 hp v2 v3 v4

private theorem clause482 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause424 P h v0 v1 hp
  · exact clause481 P h v0 v1 hp v2 v3

private theorem clause483 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause482 P h v0 v1 v2 hp
  · exact clause417 P h hp

private theorem clause484 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause54 P h hp v4 v2 v3 v6 v7
  · exact clause42 P h v1 hp v0 v2 v5 v6

private theorem clause485 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause314 P h v0 v1 hp v2 v3 v4 v6
  · exact clause484 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause486 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v5
  · exact clause485 P h v0 v1 hp v2 v3 v4 v5

private theorem clause487 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause486 P h v0 v1 v2 v3 v4 hp
  · exact clause463 P h v2 hp

private theorem clause488 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause487 P h v0 v1 v2 v3 hp
  · exact clause483 P h v0 v1 hp

private theorem clause489 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 2 = false) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause424 P h v0 v1 hp
  · exact clause488 P h v0 v1 v2 hp

private theorem clause490 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause67 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause491 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v2 v3
  · exact clause490 P h v0 v1 hp v2 v4 v5

private theorem clause492 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause491 P h v0 v1 hp v2 v3 v4
  · exact clause94 P h v2 v4 hp

private theorem clause493 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause492 P h v0 v1 hp v2 v3
  · exact clause93 P h hp v3

private theorem clause494 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v1
  · exact clause493 P h hp v0 v1 v2

private theorem clause495 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause494 P h v0 v1 hp
  · exact clause417 P h hp

private theorem clause496 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause497 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v2 v3
  · exact clause496 P h v0 v1 hp v2 v4 v5

private theorem clause498 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause497 P h hp v2 v3 v4 v6 v7
  · exact clause56 P h v1 v2 v0 hp v5 v6

private theorem clause499 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause498 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause94 P h v3 v6 hp

private theorem clause500 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause495 P h v2 hp
  · exact clause499 P h v0 v1 v2 v3 v4 hp v5

private theorem clause501 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause500 P h v2 hp v3 v4 v6 v7
  · exact clause42 P h v1 hp v0 v2 v5 v6

private theorem clause502 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause501 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause93 P h hp v6

private theorem clause503 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause489 P h v0 v1 hp
  · exact clause502 P h v0 v1 v2 hp v3 v4 v5

private theorem clause504 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause503 P h v0 v1 v2 v3 hp v4
  · exact clause483 P h v0 v1 hp

private theorem clause505 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause424 P h v0 v1 hp
  · exact clause504 P h v0 v1 v2 hp v3

private theorem clause506 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause505 P h v0 v1 v2 hp
  · exact clause417 P h hp

private theorem clause507 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause431 P h v0 v1 v2 hp v6
  · exact clause61 P h v3 v4 v2 hp v5 v6

private theorem clause508 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause37 P h v1 hp v0 v2 v4 v5
  · exact clause507 P h v0 v1 v2 hp v3 v5 v6

private theorem clause509 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause495 P h v3 hp
  · exact clause508 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause510 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause509 P h v0 v1 hp v2 v3 v4
  · exact clause506 P h v0 v1 hp

private theorem clause511 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause489 P h v0 v1 hp
  · exact clause510 P h v0 v1 hp v2 v3

private theorem clause512 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause511 P h v0 v1 v2 hp
  · exact clause483 P h v0 v1 hp

private theorem clause513 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause424 P h v0 v1 hp
  · exact clause512 P h v0 v1 hp

private theorem clause514 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause26 P h hp v4 v2 v3 v6 v7
  · exact clause18 P h v1 hp v0 v2 v5 v6

private theorem clause515 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause270 P h hp v2 v3 v6
  · exact clause514 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause516 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause515 P h v0 v1 v2 v3 v4 hp v5
  · exact clause264 P h v2 v3 hp v5

private theorem clause517 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause516 P h hp v0 v1 v2 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause518 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause517 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause519 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause513 P h v0 hp
  · exact clause518 P h v0 hp v1 v2 v3

private theorem clause520 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause519 P h v0 v1 hp v2
  · exact clause110 P h hp

private theorem clause521 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause520 P h v0 hp v1

private theorem clause522 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause56 P h v3 v5 v2 v4 hp v7
  · exact clause46 P h v1 v3 v0 v2 v6 hp

private theorem clause523 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause522 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause231 P h v0 v1 hp v3 v4 v5 v6

private theorem clause524 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause229 P h v0 v1 hp v2 v3 v4 v5
  · exact clause523 P h v0 v1 hp v2 v3 v4 v5

private theorem clause525 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause66 P h v2 v4 hp v3 v6 v7
  · exact clause524 P h v0 v1 hp v2 v5 v6

private theorem clause526 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause525 P h v0 v1 v2 hp v4 v5 v6 v7
  · exact clause4 P h v3 hp v4

private theorem clause527 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v3 v4
  · exact clause526 P h v0 v1 v2 hp v3 v5 v6 v7

private theorem clause528 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause527 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause94 P h v3 v6 hp

private theorem clause529 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause528 P h v0 v1 v2 hp v3 v4 v5
  · exact clause93 P h hp v5

private theorem clause530 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v3
  · exact clause529 P h v0 v1 hp v2 v3 v4

private theorem clause531 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause530 P h v0 v1 hp v2 v3
  · exact clause521 P h v0 hp

private theorem clause532 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.sgn 2 8 = -1) (v2 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause513 P h v0 hp
  · exact clause531 P h v0 hp v1 v2

private theorem clause533 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause532 P h v0 v1 hp
  · exact clause417 P h hp

private theorem clause534 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause45 P h v1 v2 v0 hp v5 v6
  · exact clause54 P h v2 v4 hp v3 v6 v7

private theorem clause535 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause534 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause218 P h v0 v1 v3 v4 v5 hp v6

private theorem clause536 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause535 P h v0 v1 hp v2 v3 v4 v5
  · exact clause216 P h v0 v1 hp v2 v3 v4 v5

private theorem clause537 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause536 P h v0 v1 v2 hp v3 v4
  · exact clause495 P h hp v4

private theorem clause538 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v3
  · exact clause537 P h v0 v1 hp v2 v3

private theorem clause539 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause538 P h v0 v1 v2 hp
  · exact clause533 P h v0 hp

private theorem clause540 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause539 P h v0 v1 hp
  · exact clause521 P h v0 hp

private theorem clause541 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) : False := by
  cases hp : P.lt 6 0 2
  · exact clause513 P h v0 hp
  · exact clause540 P h v0 hp

private theorem clause542 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause16 P h v1 hp v0 v2 v5 v6
  · exact clause33 P h hp v4 v2 v3 v6 v7

private theorem clause543 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause205 P h v3 v4 hp v6
  · exact clause542 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause544 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause199 P h hp v2 v3 v5
  · exact clause543 P h v0 v1 hp v2 v3 v4 v5

private theorem clause545 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause544 P h hp v0 v1 v2 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause546 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause545 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause547 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause546 P h hp v0 v1 v2 v3
  · exact clause541 P h hp

private theorem clause548 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause547 P h v0 v1 hp v2
  · exact clause110 P h hp

private theorem clause549 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause548 P h v0 hp v1

private theorem clause550 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause54 P h v3 v5 v2 v4 hp v7
  · exact clause44 P h v1 v3 v0 v2 v6 hp

private theorem clause551 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause550 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause495 P h hp v6

private theorem clause552 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v5
  · exact clause551 P h v0 v1 v2 v3 hp v4 v5

private theorem clause553 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause549 P h v1 hp
  · exact clause552 P h v0 v1 v2 v3 hp v4

private theorem clause554 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause553 P h hp v0 v1 v2 v3
  · exact clause541 P h hp

private theorem clause555 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause48 P h v1 v3 v0 v2 v6 hp
  · exact clause60 P h v3 v5 v2 v4 hp v7

private theorem clause556 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause554 P h v1 v2 hp v6
  · exact clause555 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause557 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause556 P h v0 v1 v2 v3 hp v4 v5
  · exact clause495 P h hp v5

private theorem clause558 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v4
  · exact clause557 P h v0 v1 v2 hp v3 v4

private theorem clause559 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause549 P h v1 hp
  · exact clause558 P h v0 v1 v2 hp v3

private theorem clause560 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause559 P h hp v0 v1 v2
  · exact clause541 P h hp

private theorem clause561 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause43 P h v1 v3 v0 v2 v6 hp
  · exact clause52 P h v3 v5 v2 v4 hp v7

private theorem clause562 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause561 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause180 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause563 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause562 P h v0 v1 hp v2 v3 v4 v5
  · exact clause560 P h v1 hp v5

private theorem clause564 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause563 P h v0 v1 v2 hp v3 v4
  · exact clause495 P h hp v4

private theorem clause565 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v3
  · exact clause564 P h v0 v1 hp v2 v3

private theorem clause566 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause549 P h v1 hp
  · exact clause565 P h v0 v1 hp v2

private theorem clause567 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause566 P h hp v0 v1
  · exact clause541 P h hp

private theorem clause568 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause15 P h v1 hp v0 v2 v5 v6
  · exact clause27 P h hp v4 v2 v3 v6 v7

private theorem clause569 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause568 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause336 P h hp v2 v3 v6

private theorem clause570 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause569 P h v0 v1 v2 v3 v4 hp v5
  · exact clause121 P h v2 v3 hp v5

private theorem clause571 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause570 P h hp v0 v1 v2 v4 v5
  · exact clause75 P h hp v3 v4

private theorem clause572 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause571 P h hp v0 v1 v2 v3 v4
  · exact clause74 P h hp v2 v3

private theorem clause573 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause572 P h hp v0 v1 v2 v3
  · exact clause541 P h hp

private theorem clause574 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause573 P h v0 v1 hp v2
  · exact clause110 P h hp

private theorem clause575 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause12 P h hp
  · exact clause574 P h v0 hp v1

private theorem clause576 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause35 P h v1 v3 v0 v2 hp v4
  · exact clause575 P h v1 hp

private theorem clause577 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause576 P h v0 v1 v2 v3 hp
  · exact clause52 P h v3 v5 v2 v4 hp v6

private theorem clause578 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause577 P h v0 hp v1 v2 v3 v4 v5
  · exact clause567 P h hp v5

private theorem clause579 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause578 P h v0 v1 v2 v3 hp v4
  · exact clause495 P h hp v4

private theorem clause580 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v3
  · exact clause579 P h v0 v1 v2 hp v3

private theorem clause581 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause580 P h hp v0 v1 v2
  · exact clause541 P h hp

private theorem clause582 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause58 P h v3 v5 v2 v4 hp v7
  · exact clause39 P h v1 v3 v0 v2 v6 hp

private theorem clause583 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause582 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause575 P h v1 hp

private theorem clause584 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause581 P h v2 hp v5
  · exact clause583 P h v0 v1 v2 hp v3 v4 v5

private theorem clause585 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause584 P h v0 hp v1 v2 v3 v4
  · exact clause567 P h hp v4

private theorem clause586 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause585 P h v0 v1 v2 hp v3
  · exact clause495 P h hp v3

private theorem clause587 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v2
  · exact clause586 P h v0 v1 hp v2

private theorem clause588 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause587 P h hp v0 v1
  · exact clause541 P h hp

private theorem clause589 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause40 P h v1 v3 v0 v2 v6 hp
  · exact clause60 P h v3 v5 v2 v4 hp v7

private theorem clause590 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause589 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause575 P h v1 hp

private theorem clause591 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause588 P h hp v5
  · exact clause590 P h v0 v1 hp v2 v3 v4 v5

private theorem clause592 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause591 P h v0 hp v1 v2 v3 v4
  · exact clause567 P h hp v4

private theorem clause593 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause592 P h v0 v1 v2 hp v3
  · exact clause495 P h hp v3

private theorem clause594 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v2
  · exact clause593 P h v0 v1 hp v2

private theorem clause595 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause594 P h hp v0 v1
  · exact clause541 P h hp

private theorem clause596 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause54 P h v3 v5 v2 v4 hp v7
  · exact clause36 P h v1 v3 v0 v2 v6 hp

private theorem clause597 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 1 2 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause596 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause575 P h v1 hp

private theorem clause598 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause597 P h v0 v1 v2 hp v3 v4 v5
  · exact clause595 P h hp v5

private theorem clause599 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause588 P h hp v4
  · exact clause598 P h v0 v1 hp v2 v3 v4

private theorem clause600 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 8 1 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause599 P h v0 hp v1 v2 v3
  · exact clause567 P h hp v3

private theorem clause601 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 8 1 2 = true) (v2 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause600 P h v0 v1 hp v2
  · exact clause495 P h hp v2

private theorem clause602 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause444 P h hp v1
  · exact clause601 P h v0 hp v1

private theorem clause603 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause602 P h hp v0
  · exact clause541 P h hp

private theorem clause604 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause605 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v2 v3
  · exact clause604 P h v0 v1 hp v2 v4 v5

private theorem clause606 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause605 P h hp v2 v3 v4 v6 v7
  · exact clause56 P h v1 v2 v0 hp v5 v6

private theorem clause607 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause606 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause94 P h v3 v6 hp

private theorem clause608 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause607 P h v2 v3 v4 v5 hp v7 v8
  · exact clause36 P h v1 v3 v0 v2 v6 hp

private theorem clause609 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v6
  · exact clause608 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause610 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause609 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause93 P h hp v6

private theorem clause611 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause610 P h v0 hp v1 v2 v3 v4 v5
  · exact clause549 P h hp v3

private theorem clause612 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause603 P h hp
  · exact clause611 P h v0 v1 v2 v3 hp v4

private theorem clause613 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause612 P h hp v0 v1 v2 v3
  · exact clause541 P h hp

private theorem clause614 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause613 P h v0 v1 v2 hp
  · exact clause417 P h hp

private theorem clause615 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause616 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v2 v3
  · exact clause615 P h v0 v1 hp v2 v4 v5

private theorem clause617 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause616 P h hp v2 v3 v4 v6 v7
  · exact clause62 P h v1 v2 v0 hp v5 v6

private theorem clause618 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause617 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause94 P h v3 v6 hp

private theorem clause619 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause40 P h v1 v3 v0 v2 v6 hp
  · exact clause618 P h v2 v3 v4 v5 hp v7 v8

private theorem clause620 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v6
  · exact clause619 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause621 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause620 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause93 P h hp v6

private theorem clause622 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause614 P h v2 hp v3
  · exact clause621 P h v0 v1 v2 hp v3 v4 v5

private theorem clause623 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause622 P h v0 hp v1 v2 v3 v4
  · exact clause549 P h hp v2

private theorem clause624 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause603 P h hp
  · exact clause623 P h v0 v1 v2 hp v3

private theorem clause625 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause624 P h hp v0 v1 v2
  · exact clause541 P h hp

private theorem clause626 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause625 P h v0 v1 hp
  · exact clause417 P h hp

private theorem clause627 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause628 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v2 v3
  · exact clause627 P h v0 v1 hp v2 v4 v5

private theorem clause629 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause628 P h hp v2 v3 v4 v6 v7
  · exact clause61 P h v1 v2 v0 hp v5 v6

private theorem clause630 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause629 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause94 P h v3 v6 hp

private theorem clause631 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause630 P h v2 v3 v4 v5 hp v7 v8
  · exact clause39 P h v1 v3 v0 v2 v6 hp

private theorem clause632 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v6
  · exact clause631 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause633 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause632 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause93 P h hp v6

private theorem clause634 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause633 P h v0 v1 hp v2 v3 v4 v5
  · exact clause626 P h hp v3

private theorem clause635 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause634 P h v0 hp v1 v2 v3 v4
  · exact clause549 P h hp v2

private theorem clause636 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause603 P h hp
  · exact clause635 P h v0 v1 v2 hp v3

private theorem clause637 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause636 P h hp v0 v1 v2
  · exact clause541 P h hp

private theorem clause638 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause637 P h v0 v1 hp
  · exact clause417 P h hp

private theorem clause639 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause640 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v2 v3
  · exact clause639 P h v0 v1 hp v2 v4 v5

private theorem clause641 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause640 P h hp v2 v3 v4 v6 v7
  · exact clause55 P h v1 v2 v0 hp v5 v6

private theorem clause642 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause641 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause94 P h v3 v6 hp

private theorem clause643 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause35 P h v1 v3 v0 v2 v6 hp
  · exact clause642 P h v2 v3 v4 v5 hp v7 v8

private theorem clause644 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v6
  · exact clause643 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause645 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause644 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause93 P h hp v6

private theorem clause646 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause645 P h v0 v1 v2 hp v3 v4 v5
  · exact clause638 P h hp v3

private theorem clause647 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause646 P h v0 v1 hp v2 v3 v4
  · exact clause626 P h hp v2

private theorem clause648 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause647 P h v0 hp v1 v2 v3
  · exact clause549 P h hp v1

private theorem clause649 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause603 P h hp
  · exact clause648 P h v0 v1 hp v2

private theorem clause650 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 6 = 1) (v1 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause649 P h hp v0 v1
  · exact clause541 P h hp

private theorem clause651 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause650 P h v0 hp
  · exact clause417 P h hp

private theorem clause652 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause653 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause652 P h hp v2 v3 v4 v6 v7
  · exact clause55 P h v1 v2 v0 hp v5 v6

private theorem clause654 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v3 v4
  · exact clause653 P h v0 v1 v2 hp v3 v5 v6 v7

private theorem clause655 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause43 P h v1 v3 v0 v2 v7 hp
  · exact clause654 P h v2 v3 v4 v5 v6 hp v8 v9

private theorem clause656 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause655 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause94 P h v5 v8 hp

private theorem clause657 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause575 P h hp v5
  · exact clause656 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause658 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v5
  · exact clause657 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause659 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause658 P h v0 v1 v2 hp v3 v4 v5
  · exact clause93 P h hp v5

private theorem clause660 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause651 P h hp
  · exact clause659 P h v0 v1 v2 hp v3 v4

private theorem clause661 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause603 P h hp
  · exact clause660 P h v0 v1 v2 hp v3

private theorem clause662 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause661 P h hp v0 v1 v2
  · exact clause541 P h hp

private theorem clause663 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause662 P h v0 v1 hp
  · exact clause417 P h hp

private theorem clause664 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause665 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause664 P h hp v2 v3 v4 v6 v7
  · exact clause61 P h v1 v2 v0 hp v5 v6

private theorem clause666 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v3 v4
  · exact clause665 P h v0 v1 v2 hp v3 v5 v6 v7

private theorem clause667 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause666 P h v2 v3 v4 v5 v6 hp v8 v9
  · exact clause47 P h v1 v3 v0 v2 v7 hp

private theorem clause668 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause667 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause94 P h v5 v8 hp

private theorem clause669 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause575 P h hp v5
  · exact clause668 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause670 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v5
  · exact clause669 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause671 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause670 P h v0 v1 v2 hp v3 v4 v5
  · exact clause93 P h hp v5

private theorem clause672 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause663 P h v1 hp
  · exact clause671 P h v0 v1 hp v2 v3 v4

private theorem clause673 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause651 P h hp
  · exact clause672 P h v0 v1 hp v2 v3

private theorem clause674 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause603 P h hp
  · exact clause673 P h v0 v1 hp v2

private theorem clause675 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause674 P h hp v0 v1
  · exact clause541 P h hp

private theorem clause676 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause675 P h v0 hp
  · exact clause417 P h hp

private theorem clause677 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause678 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause677 P h hp v2 v3 v4 v6 v7
  · exact clause62 P h v1 v2 v0 hp v5 v6

private theorem clause679 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v3 v4
  · exact clause678 P h v0 v1 v2 hp v3 v5 v6 v7

private theorem clause680 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause48 P h v1 v3 v0 v2 v7 hp
  · exact clause679 P h v2 v3 v4 v5 v6 hp v8 v9

private theorem clause681 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause680 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause94 P h v5 v8 hp

private theorem clause682 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause575 P h hp v5
  · exact clause681 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause683 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v5
  · exact clause682 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause684 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause683 P h v0 v1 v2 hp v3 v4 v5
  · exact clause93 P h hp v5

private theorem clause685 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause676 P h hp
  · exact clause684 P h v0 hp v1 v2 v3 v4

private theorem clause686 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause651 P h hp
  · exact clause685 P h v0 v1 hp v2 v3

private theorem clause687 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause603 P h hp
  · exact clause686 P h v0 v1 hp v2

private theorem clause688 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause687 P h hp v0 v1
  · exact clause541 P h hp

private theorem clause689 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause688 P h v0 hp
  · exact clause417 P h hp

private theorem clause690 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause66 P h v1 v3 v0 hp v4 v5
  · exact clause4 P h v2 hp v3

private theorem clause691 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause690 P h hp v2 v3 v4 v6 v7
  · exact clause56 P h v1 v2 v0 hp v5 v6

private theorem clause692 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause8 P h hp v3 v4
  · exact clause691 P h v0 v1 v2 hp v3 v5 v6 v7

private theorem clause693 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause692 P h v2 v3 v4 v5 v6 hp v8 v9
  · exact clause44 P h v1 v3 v0 v2 v7 hp

private theorem clause694 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause693 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause94 P h v5 v8 hp

private theorem clause695 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause575 P h hp v5
  · exact clause694 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause696 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause463 P h hp v5
  · exact clause695 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause697 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause696 P h v0 v1 v2 hp v3 v4 v5
  · exact clause93 P h hp v5

private theorem clause698 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause697 P h v0 v1 hp v2 v3 v4
  · exact clause689 P h hp

private theorem clause699 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause676 P h hp
  · exact clause698 P h v0 hp v1 v2 v3

private theorem clause700 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.sgn 2 8 = -1) (v2 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause651 P h hp
  · exact clause699 P h v0 hp v1 v2

private theorem clause701 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause603 P h hp
  · exact clause700 P h v0 hp v1

private theorem clause702 (P : Pattern tenVertex14) (h : Satisfies P) (v0 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause701 P h hp v0
  · exact clause541 P h hp

private theorem clause703 (P : Pattern tenVertex14) (h : Satisfies P)  : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause702 P h hp
  · exact clause417 P h hp

theorem ten_vertex_case_14 (P : Pattern tenVertex14) : ¬ Satisfies P := by
  intro h
  exact clause703 P h
theorem ten_vertex_entry_14 : (instances 10)[14]? =
    some ("theta_1_2_8_rot0", tenVertex14) := rfl

end Thrackle

#print axioms Thrackle.ten_vertex_case_14
#print axioms Thrackle.ten_vertex_entry_14
