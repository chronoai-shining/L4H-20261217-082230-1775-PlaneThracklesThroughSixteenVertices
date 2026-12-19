import ThrackleFormula.Spec
namespace Thrackle
def tenVertex10 : Inst := ⟨10, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 3)], [(0, [0, 2, 3]), (3, [3, 4, 10])]⟩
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

private theorem clause0 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) : False := by
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 9 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 10 1 2 = true) (v2 : P.lt 10 0 2 = false) : False := by
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 10 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.lt 10 0 2 = true) : False := by
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 10 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause8 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  have h993 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h993
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause9 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  have h993 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h993
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause10 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = -1) : False := by
  have h994 := k2Parity P 0 2 3 1 2 3 10 <|
    h.k2 0 (by decide) 2 3 1 2 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 10 (by decide)
  have equation := h994
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause11 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 10 0 2 = true) (v2 : P.sgn 0 10 = -1) : False := by
  have h994 := k2Parity P 0 2 3 1 2 3 10 <|
    h.k2 0 (by decide) 2 3 1 2 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 10 (by decide)
  have equation := h994
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause12 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  have h996 := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := h996
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause13 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) : False := by
  have h996 := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := h996
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause14 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause15 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause16 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause17 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause18 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause19 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause20 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause21 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause22 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause23 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause24 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause25 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause26 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause27 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause28 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause29 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have h999 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h999
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause30 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause31 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = 1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause32 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause33 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause34 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause35 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause36 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause37 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause38 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause39 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = 1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause40 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause41 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  have h1000 := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := h1000
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause42 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 0 10 = -1) : False := by
  have h1001 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 9 (by decide)
  have rev5 := P.sgn_anti 0 10 (by decide)
  have equation := h1001
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause43 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 0 10 = 1) : False := by
  have h1001 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 9 (by decide)
  have rev5 := P.sgn_anti 0 10 (by decide)
  have equation := h1001
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause44 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 0 10 = -1) : False := by
  have h1001 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 9 (by decide)
  have rev5 := P.sgn_anti 0 10 (by decide)
  have equation := h1001
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause45 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 0 10 = 1) : False := by
  have h1001 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 9 (by decide)
  have rev5 := P.sgn_anti 0 10 (by decide)
  have equation := h1001
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause46 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 0 10 = -1) : False := by
  have h1001 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 9 (by decide)
  have rev5 := P.sgn_anti 0 10 (by decide)
  have equation := h1001
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause47 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 0 10 = 1) : False := by
  have h1001 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 9 (by decide)
  have rev5 := P.sgn_anti 0 10 (by decide)
  have equation := h1001
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause48 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 0 10 = -1) : False := by
  have h1001 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 9 (by decide)
  have rev5 := P.sgn_anti 0 10 (by decide)
  have equation := h1001
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause49 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 0 10 = 1) : False := by
  have h1001 := k2Parity P 0 2 9 1 2 9 10 <|
    h.k2 0 (by decide) 2 9 1 2 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 9 (by decide)
  have rev5 := P.sgn_anti 0 10 (by decide)
  have equation := h1001
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause50 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) : False := by
  have h1002 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := h1002
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause51 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 3 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.lt 0 9 10 = true) : False := by
  have h1013 := k2Parity P 0 3 9 3 10 9 10 <|
    h.k2 0 (by decide) 3 9 3 10 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 10 (by decide)
  have rev2 := P.sgn_anti 0 9 (by decide)
  have rev3 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have equation := h1013
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause52 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  have h1098 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h1098
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause53 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 2 4 = 1) : False := by
  have h1098 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h1098
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause54 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.sgn 2 10 = -1) : False := by
  have h1099 := k2Parity P 2 1 3 0 1 3 10 <|
    h.k2 2 (by decide) 1 3 0 1 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 10 (by decide)
  have equation := h1099
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause55 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 10 1 2 = true) (v2 : P.sgn 2 10 = -1) : False := by
  have h1099 := k2Parity P 2 1 3 0 1 3 10 <|
    h.k2 2 (by decide) 1 3 0 1 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 10 (by decide)
  have equation := h1099
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause56 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  have h1101 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause57 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h1101 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause58 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h1101 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause59 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  have h1101 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause60 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  have h1101 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause61 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  have h1101 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause62 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  have h1101 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause63 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  have h1101 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h1101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause64 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause65 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause66 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause67 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause68 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause69 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause70 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause71 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause72 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause73 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause74 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause75 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h1102 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h1102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause76 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause77 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause78 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause79 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause80 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause81 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause82 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause83 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause84 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause85 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause86 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause87 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause88 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause89 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause90 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause91 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h1103 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h1103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause92 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1106 := k2Parity P 2 1 9 0 1 9 10 <|
    h.k2 2 (by decide) 1 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1106
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause93 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = true) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1106 := k2Parity P 2 1 9 0 1 9 10 <|
    h.k2 2 (by decide) 1 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1106
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause94 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 2 4 5 = true) : False := by
  have h1107 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have equation := h1107
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause95 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 2 3 = true) (v1 : P.sgn 2 10 = 1) (v2 : P.sgn 2 9 = -1) : False := by
  have h1118 := k2Parity P 2 3 9 3 10 9 10 <|
    h.k2 2 (by decide) 3 9 3 10 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have equation := h1118
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause96 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = -1) : False := by
  have h1168 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have equation := h1168
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1] at equation

private theorem clause97 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 0 2 = true) : False := by
  have h1168 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h1168
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause98 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 4 0 2 = false) : False := by
  have h1168 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h1168
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause99 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 5 0 2 = false) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause100 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = false) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause101 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause102 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 2 4 5 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) (v5 : P.sgn 3 5 = 1) : False := by
  have h1215 := k2Parity P 5 0 3 0 2 3 4 <|
    h.k2 5 (by decide) 0 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h1215
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause103 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 0 3 = false) : False := by
  have h1224 := k2Parity P 5 0 3 0 3 3 4 <|
    h.k2 5 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := h1224
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause104 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 7 0 1 = false) : False := by
  have h1337 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have equation := h1337
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause105 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = 1) (v4 : P.lt 7 1 2 = true) : False := by
  have h1337 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h1337
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause106 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 7 0 1 = true) : False := by
  have h1337 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have equation := h1337
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause107 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 1 7 = 1) (v4 : P.lt 7 1 2 = false) : False := by
  have h1337 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h1337
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause108 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = false) : False := by
  have h1337 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h1337
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause109 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 1 2 = true) : False := by
  have h1337 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h1337
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause110 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = 1) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = false) : False := by
  have h1338 := k2Parity P 7 0 2 0 2 1 2 <|
    h.k2 7 (by decide) 0 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h1338
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause111 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 1 7 = 1) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 1 2 = true) : False := by
  have h1338 := k2Parity P 7 0 2 0 2 1 2 <|
    h.k2 7 (by decide) 0 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h1338
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause112 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 1 7 = -1) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) : False := by
  have h1338 := k2Parity P 7 0 2 0 2 1 2 <|
    h.k2 7 (by decide) 0 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h1338
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

private theorem clause113 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 1 7 = -1) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) : False := by
  have h1338 := k2Parity P 7 0 2 0 2 1 2 <|
    h.k2 7 (by decide) 0 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h1338
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

private theorem clause114 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 1 7 = 1) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) : False := by
  have h1338 := k2Parity P 7 0 2 0 2 1 2 <|
    h.k2 7 (by decide) 0 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h1338
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

private theorem clause115 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 1 7 = 1) (v2 : P.lt 7 0 1 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 1 2 = false) : False := by
  have h1364 := k2Parity P 7 1 2 0 1 1 2 <|
    h.k2 7 (by decide) 1 2 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h1364
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause116 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 3 9 = -1) (v2 : P.sgn 2 9 = -1) (v3 : P.lt 9 0 2 = false) : False := by
  have h1459 := h.k1 9 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 3 9 (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := h1459
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause117 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 3 9 = 1) (v2 : P.lt 9 0 3 = false) (v3 : P.sgn 2 9 = -1) (v4 : P.lt 9 0 2 = false) (v5 : P.lt 9 2 3 = false) : False := by
  have h1459 := h.k1 9 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 3 9 (by decide)
  have rev2 := P.not_lt 9 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 9 (by decide)
  have rev4 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 9 2 3 (by decide) (by decide) (by decide)
  have equation := h1459
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause118 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 3 9 = 1) (v2 : P.lt 9 0 3 = true) (v3 : P.sgn 2 9 = -1) (v4 : P.lt 9 0 2 = false) : False := by
  have h1459 := h.k1 9 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 3 9 (by decide)
  have rev2 := P.not_lt 9 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 9 (by decide)
  have rev4 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := h1459
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause119 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 3 9 = 1) (v3 : P.lt 9 0 3 = false) : False := by
  have h1473 := k2Parity P 9 0 3 0 3 3 10 <|
    h.k2 9 (by decide) 0 3 0 3 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 9 (by decide)
  have rev2 := P.sgn_anti 3 9 (by decide)
  have rev3 := P.not_lt 9 0 3 (by decide) (by decide) (by decide)
  have equation := h1473
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause120 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.sgn 2 10 = 1) (v2 : P.lt 10 0 2 = true) : False := by
  have h1521 := h.k1 10 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 10 (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1521
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause121 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.sgn 2 10 = -1) (v2 : P.lt 10 0 2 = false) : False := by
  have h1521 := h.k1 10 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 10 (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1521
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause122 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.sgn 2 10 = 1) : False := by
  have h1521 := h.k1 10 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 10 (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have equation := h1521
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex10,
    rev0, v0, rev1, v1] at equation

private theorem clause123 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause54 P h v1 hp v2
  · exact clause6 P h v0 hp v1

private theorem clause124 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause10 P h hp v0 v1
  · exact clause123 P h hp v0 v2

private theorem clause125 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 0 2 = true) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause7 P h v0 hp v1
  · exact clause55 P h v1 hp v2

private theorem clause126 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause125 P h hp v0 v2
  · exact clause11 P h hp v0 v1

private theorem clause127 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause124 P h hp v0 v1
  · exact clause126 P h hp v0 v1

private theorem clause128 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause60 P h v1 v3 v0 hp v4 v5
  · exact clause2 P h v2 hp v3

private theorem clause129 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause13 P h v0 hp v2 v3 v4 v5
  · exact clause128 P h v1 v2 hp v3 v6 v7

private theorem clause130 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause1 P h v0 hp v1
  · exact clause129 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause131 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause130 P h hp v0 v1 v2 v3 v4 v5
  · exact clause9 P h hp v0 v2

private theorem clause132 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause98 P h v1 v3 hp
  · exact clause131 P h hp v0 v1 v2 v3 v4

private theorem clause133 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause132 P h v0 hp v1 v2 v3
  · exact clause96 P h hp v2

private theorem clause134 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause76 P h v2 v4 hp v3 v6 v7
  · exact clause69 P h v1 v2 v0 hp v5 v6

private theorem clause140 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause72 P h v1 v2 v0 hp v5 v6
  · exact clause91 P h v2 v4 hp v3 v6 v7

private theorem clause168 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause107 P h v3 v4 v2 hp v1
  · exact clause106 P h v3 v4 v2 hp v0

private theorem clause169 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause4 P h hp v0 v1
  · exact clause168 P h hp v0 v1 v2 v3

private theorem clause173 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause105 P h v3 v4 v2 hp v1
  · exact clause104 P h v3 v4 v2 hp v0

private theorem clause174 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause173 P h hp v0 v1 v2 v3
  · exact clause3 P h hp v0 v1

private theorem clause184 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause99 P h hp v3 v2 v0
  · exact clause133 P h v0 hp v1 v2

private theorem clause185 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause72 P h v1 v2 v0 hp v5 v6
  · exact clause86 P h v2 v4 hp v3 v6 v7

private theorem clause186 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause134 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause185 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause187 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause47 P h v0 v2 v1 v3 v4 hp
  · exact clause11 P h v2 v3 hp

private theorem clause188 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 1 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause122 P h v2 hp
  · exact clause54 P h v1 v0 hp

private theorem clause189 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause188 P h v3 v4 hp
  · exact clause46 P h v0 v2 v1 v4 v5 hp

private theorem clause190 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause189 P h v0 v1 v2 hp v3 v4
  · exact clause6 P h v2 hp v3

private theorem clause191 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause190 P h v0 v1 v2 hp v3
  · exact clause187 P h v0 v1 v2 hp v3

private theorem clause192 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 0 2 = true) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause7 P h v0 hp v1
  · exact clause55 P h v1 hp v2

private theorem clause193 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause121 P h v1 v2 hp
  · exact clause192 P h v0 hp v2

private theorem clause194 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause122 P h v1 hp
  · exact clause193 P h v0 v1 hp

private theorem clause195 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause120 P h v1 hp v0
  · exact clause127 P h v1 hp

private theorem clause196 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.sgn 0 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause10 P h v0 hp v1
  · exact clause195 P h hp v1

private theorem clause197 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause194 P h v0 hp
  · exact clause196 P h v0 hp

private theorem clause198 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 3 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause119 P h hp v2 v3 v0
  · exact clause51 P h v0 v1 v2 hp

private theorem clause199 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause198 P h hp v1 v2 v4
  · exact clause118 P h v2 v4 hp v3 v0

private theorem clause200 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause199 P h v0 v1 v2 v3 hp
  · exact clause116 P h v2 hp v3 v0

private theorem clause201 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause93 P h v1 v3 v0 v2 hp v6
  · exact clause200 P h v1 v4 v5 hp

private theorem clause202 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause201 P h v0 v1 hp v2 v3 v4 v5
  · exact clause55 P h v2 hp v5

private theorem clause203 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause122 P h v3 hp
  · exact clause202 P h v0 v1 v2 v3 v4 hp

private theorem clause204 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause203 P h v1 v2 v4 v5 hp
  · exact clause187 P h v0 v2 v3 v4 hp

private theorem clause205 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause204 P h v0 v1 v2 v3 v4 hp
  · exact clause11 P h v3 v4 hp

private theorem clause206 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) : False := by
  cases hp : P.lt 9 1 2
  · exact clause205 P h v0 hp v1 v2 v3
  · exact clause5 P h v0 hp v1

private theorem clause207 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 2 = true) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause206 P h v0 v1 hp v2

private theorem clause208 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause24 P h v0 v2 v1 v3 v6 hp
  · exact clause30 P h v2 v4 v3 v5 hp v7

private theorem clause209 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause32 P h v2 v4 v3 v5 hp v7
  · exact clause25 P h v0 v2 v1 v3 v6 hp

private theorem clause210 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause208 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause209 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause211 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause36 P h v2 v3 hp v4 v6 v7
  · exact clause29 P h v0 v2 v1 hp v5 v6

private theorem clause212 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause210 P h v0 v1 hp v2 v3 v4 v6
  · exact clause211 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause213 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause28 P h v0 v2 v1 hp v5 v6
  · exact clause38 P h v2 v3 hp v4 v6 v7

private theorem clause214 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause212 P h v0 v1 v3 v4 v5 hp v6
  · exact clause213 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause215 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause210 P h v0 v1 hp v2 v3 v4 v5
  · exact clause214 P h v0 v1 hp v2 v3 v4 v5

private theorem clause216 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause43 P h v2 v4 v3 v5 hp v6
  · exact clause215 P h v0 v1 v2 v3 v7 hp

private theorem clause217 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause216 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause11 P h v4 v5 hp

private theorem clause218 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause217 P h v0 v1 hp v2 v3 v4 v5
  · exact clause207 P h hp v2 v4

private theorem clause219 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause218 P h v0 v1 v2 hp v3 v4

private theorem clause220 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause31 P h hp v3 v2 v4 v6 v7
  · exact clause28 P h v0 hp v1 v2 v5 v6

private theorem clause221 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause24 P h v0 hp v1 v2 v5 v6
  · exact clause37 P h hp v3 v2 v4 v6 v7

private theorem clause222 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause221 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause220 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause223 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause29 P h v0 v2 v1 v3 v6 hp
  · exact clause39 P h v2 v4 v3 v5 hp v7

private theorem clause224 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause222 P h v0 v1 hp v3 v4 v5 v6
  · exact clause223 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause225 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause33 P h v2 v4 v3 v5 hp v7
  · exact clause25 P h v0 v2 v1 v3 v6 hp

private theorem clause226 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause225 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause224 P h v0 v1 hp v3 v4 v5 v6

private theorem clause227 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause222 P h v0 v1 hp v2 v3 v4 v5
  · exact clause226 P h v0 v1 hp v2 v3 v4 v5

private theorem clause228 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause227 P h v0 v1 v2 v3 v7 hp
  · exact clause45 P h v2 v4 v3 v5 hp v6

private theorem clause229 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause228 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause11 P h v4 v5 hp

private theorem clause230 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause219 P h v0 v1 hp v4 v5
  · exact clause229 P h v0 v1 v2 hp v3 v4 v5

private theorem clause231 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause230 P h v0 v1 v2 hp v3 v4

private theorem clause232 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause24 P h v0 v2 v1 hp v5 v6
  · exact clause35 P h v2 v3 hp v4 v6 v7

private theorem clause233 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause40 P h v2 v3 hp v4 v6 v7
  · exact clause29 P h v0 v2 v1 hp v5 v6

private theorem clause234 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause232 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause233 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause235 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause25 P h v0 hp v1 v2 v5 v6
  · exact clause41 P h hp v3 v2 v4 v6 v7

private theorem clause236 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause234 P h v0 v1 v3 v4 v5 hp v6
  · exact clause235 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause237 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause34 P h hp v3 v2 v4 v6 v7
  · exact clause28 P h v0 hp v1 v2 v5 v6

private theorem clause238 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause237 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause236 P h v0 v1 hp v2 v3 v4 v6

private theorem clause239 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause234 P h v0 v1 v2 v3 v4 hp v5
  · exact clause238 P h v0 v1 v2 v3 v4 hp v5

private theorem clause240 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause49 P h v2 v4 v3 v5 hp v6
  · exact clause239 P h v0 v1 v2 v3 v7 hp

private theorem clause241 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause240 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause11 P h v4 v5 hp

private theorem clause242 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause231 P h v0 v1 hp v4 v5
  · exact clause241 P h v0 v1 hp v2 v3 v4 v5

private theorem clause243 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause219 P h v0 v1 hp v3 v4
  · exact clause242 P h v0 v1 hp v2 v3 v4

private theorem clause244 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause243 P h v0 v1 hp v2 v3

private theorem clause245 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause1 P h v0 hp v1
  · exact clause63 P h v1 v3 hp v2 v4 v5

private theorem clause246 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause245 P h hp v0 v1 v2 v4 v5
  · exact clause9 P h hp v0 v3

private theorem clause247 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause98 P h v2 v3 hp
  · exact clause246 P h hp v0 v1 v2 v3 v4

private theorem clause248 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause247 P h v0 v1 hp v2 v3
  · exact clause96 P h hp v2

private theorem clause249 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause9 P h v0 v1 hp
  · exact clause97 P h hp v2 v1

private theorem clause250 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1 P h hp v0 v1
  · exact clause249 P h hp v1 v2

private theorem clause251 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause52 P h hp v0 v1
  · exact clause250 P h v0 hp v1

private theorem clause252 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause59 P h hp v2 v0 v1 v3 v4
  · exact clause53 P h hp v0 v3

private theorem clause253 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause251 P h hp v2
  · exact clause252 P h hp v0 v1 v2 v3

private theorem clause254 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause253 P h v0 v1 hp v2
  · exact clause248 P h v0 v1 hp v2

private theorem clause255 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause88 P h v3 v5 v2 v4 hp v7
  · exact clause72 P h v1 v3 v0 v2 v6 hp

private theorem clause256 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause255 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause254 P h hp v0 v5

private theorem clause257 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause73 P h v1 v3 v0 v2 v6 hp
  · exact clause90 P h v3 v5 v2 v4 hp v7

private theorem clause258 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause256 P h v1 hp v2 v3 v4 v5 v6
  · exact clause257 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause259 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause258 P h hp v0 v1 v2 v3 v4 v5
  · exact clause254 P h hp v0 v4

private theorem clause260 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause58 P h hp v2 v0 v1 v3 v4
  · exact clause53 P h hp v0 v3

private theorem clause261 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause251 P h hp v2
  · exact clause260 P h hp v0 v1 v2 v3

private theorem clause262 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause1 P h v0 hp v1
  · exact clause62 P h v1 v3 hp v2 v4 v5

private theorem clause263 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause262 P h hp v0 v1 v2 v4 v5
  · exact clause9 P h hp v0 v3

private theorem clause264 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause98 P h v2 v3 hp
  · exact clause263 P h hp v0 v1 v2 v3 v4

private theorem clause265 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause264 P h v0 v1 hp v2 v3
  · exact clause96 P h hp v2

private theorem clause266 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause261 P h v0 v1 hp v2
  · exact clause265 P h v0 v1 hp v2

private theorem clause267 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1 P h hp v0 v1
  · exact clause9 P h hp v1 v2

private theorem clause268 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause98 P h v1 v2 hp
  · exact clause267 P h v0 hp v1

private theorem clause269 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause268 P h v0 hp v1
  · exact clause96 P h hp v1

private theorem clause270 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause251 P h v0 hp
  · exact clause269 P h v0 hp

private theorem clause271 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause75 P h v1 v3 v0 v2 v6 hp
  · exact clause90 P h v3 v5 v2 v4 hp v7

private theorem clause272 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause88 P h v3 v5 v2 v4 hp v7
  · exact clause74 P h v1 v3 v0 v2 v6 hp

private theorem clause273 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause272 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause271 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause274 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause34 P h hp v3 v2 v4 v6 v7
  · exact clause28 P h v0 hp v1 v2 v5 v6

private theorem clause275 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause274 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause236 P h v0 v1 hp v2 v3 v4 v6

private theorem clause276 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause234 P h v0 v1 v2 v3 v4 hp v5
  · exact clause275 P h v0 v1 v2 v3 v4 hp v5

private theorem clause277 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause48 P h v2 v4 v3 v5 hp v6
  · exact clause276 P h v0 v1 v2 v3 v7 hp

private theorem clause278 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause122 P h hp v7
  · exact clause277 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause279 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 1 2 = false) (v6 : P.lt 10 0 2 = false) (v7 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause278 P h v0 v1 v2 v3 v4 v6 v7 hp
  · exact clause54 P h v6 v5 hp

private theorem clause280 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause279 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause6 P h v4 hp v5

private theorem clause281 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause280 P h v0 v1 v2 v3 v4 hp v5
  · exact clause244 P h v0 v1 hp v5

private theorem clause282 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause281 P h v0 v1 v2 v3 hp v4

private theorem clause283 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause117 P h v2 v4 hp v3 v0 v1
  · exact clause118 P h v2 v4 hp v3 v0

private theorem clause284 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause283 P h v0 v1 v2 v3 hp
  · exact clause116 P h v2 hp v3 v0

private theorem clause285 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 2 3
  · exact clause284 P h v0 hp v1 v3
  · exact clause95 P h hp v2 v3

private theorem clause286 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause92 P h v1 v3 v0 v2 hp v5
  · exact clause285 P h v1 v4 v5 hp

private theorem clause287 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause286 P h v0 v1 v2 v3 v4 hp
  · exact clause54 P h v3 v2 hp

private theorem clause288 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 1 2 = false) (v5 : P.lt 10 0 2 = false) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause287 P h v1 v2 v4 v5 hp
  · exact clause191 P h v0 v2 v3 hp

private theorem clause289 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) : False := by
  cases hp : P.lt 9 1 2
  · exact clause288 P h v0 hp v1 v2 v3 v4
  · exact clause5 P h v0 hp v1

private theorem clause290 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) : False := by
  cases hp : P.lt 10 1 2
  · exact clause289 P h v0 v1 v2 hp v3
  · exact clause6 P h v2 hp v3

private theorem clause291 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause290 P h v2 hp v3 v4
  · exact clause282 P h v0 v1 v2 hp v5

private theorem clause292 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause291 P h v0 v1 v2 v3 hp v4
  · exact clause244 P h v0 v1 hp v4

private theorem clause293 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause292 P h v0 v1 v2 hp v3

private theorem clause294 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause33 P h v2 v4 v3 v5 hp v7
  · exact clause25 P h v0 v2 v1 v3 v6 hp

private theorem clause295 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause294 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause224 P h v0 v1 hp v3 v4 v5 v6

private theorem clause296 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause222 P h v0 v1 hp v2 v3 v4 v5
  · exact clause295 P h v0 v1 hp v2 v3 v4 v5

private theorem clause297 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause42 P h v2 v3 hp v4 v7 v5
  · exact clause296 P h v0 v1 v2 hp v6 v7

private theorem clause298 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause122 P h hp v7
  · exact clause297 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause299 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 1 2 = false) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause298 P h v0 v1 v2 v3 v5 v6 v7 hp
  · exact clause54 P h v5 v4 hp

private theorem clause300 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause299 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause6 P h v3 hp v4

private theorem clause301 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause300 P h v0 v1 hp v2 v3 v4 v5
  · exact clause293 P h v0 v1 hp v4

private theorem clause302 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause301 P h v0 v1 v2 hp v3 v4
  · exact clause244 P h v0 v1 hp v3

private theorem clause303 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause302 P h v0 v1 hp v2 v3

private theorem clause304 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause28 P h v0 v2 v1 hp v5 v6
  · exact clause38 P h v2 v3 hp v4 v6 v7

private theorem clause305 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause212 P h v0 v1 v3 v4 v5 hp v6
  · exact clause304 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause306 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause210 P h v0 v1 hp v2 v3 v4 v5
  · exact clause305 P h v0 v1 hp v2 v3 v4 v5

private theorem clause307 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause306 P h v0 v1 v2 hp v6 v7
  · exact clause44 P h v2 v3 hp v4 v7 v5

private theorem clause308 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause122 P h hp v7
  · exact clause307 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause309 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 1 2 = false) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause308 P h v0 v1 v2 v3 v5 v6 v7 hp
  · exact clause54 P h v5 v4 hp

private theorem clause310 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause309 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause6 P h v3 hp v4

private theorem clause311 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause303 P h v0 v1 v5 hp
  · exact clause310 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause312 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause311 P h v0 v1 hp v2 v3 v4
  · exact clause293 P h v0 v1 hp v4

private theorem clause313 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause312 P h v0 v1 v2 hp v3
  · exact clause244 P h v0 v1 hp v3

private theorem clause314 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause313 P h v0 v1 hp v2

private theorem clause315 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause80 P h v2 v4 hp v3 v6 v7
  · exact clause71 P h v1 v2 v0 hp v5 v6

private theorem clause316 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause315 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause273 P h v0 v1 hp v2 v3 v4 v6

private theorem clause317 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause316 P h v0 v1 v2 v3 v5 v6 hp
  · exact clause169 P h v2 v3 v4 hp

private theorem clause318 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause314 P h v2 v4 hp
  · exact clause317 P h v0 v1 v3 v4 hp v5 v6

private theorem clause319 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause4 P h hp v2 v3
  · exact clause318 P h v0 v1 hp v2 v3 v4 v5

private theorem clause320 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause70 P h v1 v2 v0 hp v5 v6
  · exact clause82 P h v2 v4 hp v3 v6 v7

private theorem clause321 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause320 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause273 P h v0 v1 hp v2 v3 v4 v6

private theorem clause322 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause321 P h v0 v1 v2 v3 v5 v6 hp
  · exact clause169 P h v2 v3 v4 hp

private theorem clause323 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause314 P h v2 v4 hp
  · exact clause322 P h v0 v1 v3 v4 hp v5 v6

private theorem clause324 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause323 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause319 P h v0 v1 v3 v4 v5 hp

private theorem clause325 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause4 P h hp v2 v3
  · exact clause324 P h v0 v1 hp v2 v3 v4

private theorem clause326 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause111 P h v3 v4 v2 hp v0 v1
  · exact clause109 P h v3 v4 v2 hp v0 v1

private theorem clause327 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause17 P h v0 hp v1 v2 v5 v6
  · exact clause38 P h hp v3 v2 v4 v6 v7

private theorem clause328 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause30 P h hp v3 v2 v4 v6 v7
  · exact clause20 P h v0 hp v1 v2 v5 v6

private theorem clause329 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause328 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause327 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause330 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause16 P h v0 hp v1 v2 v5 v6
  · exact clause36 P h hp v3 v2 v4 v6 v7

private theorem clause331 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause330 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause329 P h v0 v1 v3 v4 v5 hp v6

private theorem clause332 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause32 P h hp v3 v2 v4 v6 v7
  · exact clause21 P h v0 hp v1 v2 v5 v6

private theorem clause333 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause331 P h v0 v1 hp v2 v3 v4 v6
  · exact clause332 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause334 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause333 P h v0 v1 v2 v3 v4 hp v5
  · exact clause329 P h v0 v1 v2 v3 v4 hp v5

private theorem clause335 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 1 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause122 P h v2 hp
  · exact clause54 P h v1 v0 hp

private theorem clause336 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause335 P h v3 v4 hp
  · exact clause44 P h v0 v2 v1 v4 v5 hp

private theorem clause337 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause336 P h v0 v1 v2 hp v3 v4
  · exact clause6 P h v2 hp v3

private theorem clause338 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 2 = false) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause337 P h v0 v1 hp v2 v3

private theorem clause339 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause45 P h v0 v2 v1 v3 v4 hp
  · exact clause11 P h v2 v3 hp

private theorem clause340 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause338 P h v0 v1 hp v3
  · exact clause339 P h v0 v1 v2 hp v3

private theorem clause341 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause334 P h v0 v1 v2 hp v4 v5
  · exact clause340 P h v2 hp v3 v5

private theorem clause342 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause341 P h v0 v1 v2 hp v3 v4

private theorem clause343 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause191 P h v2 hp v3 v5
  · exact clause35 P h v0 v2 v1 hp v4 v5

private theorem clause344 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause342 P h v0 v1 hp v5 v7
  · exact clause343 P h v2 v3 hp v4 v6 v7

private theorem clause345 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause344 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause21 P h v0 hp v1 v2 v4 v5

private theorem clause346 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause345 P h v0 v1 v2 hp v3 v4 v5

private theorem clause347 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause16 P h v0 hp v1 v2 v5 v6
  · exact clause40 P h hp v3 v2 v4 v6 v7

private theorem clause348 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause191 P h v3 hp v4 v7
  · exact clause347 P h v0 v1 v2 v3 hp v5 v6 v7

private theorem clause349 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause348 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause346 P h v0 v1 hp v4 v5 v6

private theorem clause350 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause342 P h v0 v1 hp v3 v5
  · exact clause349 P h v0 v1 hp v2 v3 v4 v5

private theorem clause351 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause350 P h v0 v1 hp v2 v3 v4

private theorem clause352 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause34 P h hp v3 v2 v4 v6 v7
  · exact clause20 P h v0 hp v1 v2 v5 v6

private theorem clause353 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause191 P h v3 hp v4 v7
  · exact clause352 P h v0 v1 v2 v3 hp v5 v6 v7

private theorem clause354 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause351 P h v0 v1 v5 hp v6
  · exact clause353 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause355 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause342 P h v0 v1 hp v4 v5
  · exact clause354 P h v0 v1 v2 hp v3 v4 v5

private theorem clause356 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause355 P h v0 v1 v2 hp v3 v4

private theorem clause357 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause17 P h v0 hp v1 v2 v5 v6
  · exact clause41 P h hp v3 v2 v4 v6 v7

private theorem clause358 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause191 P h v3 hp v4 v7
  · exact clause357 P h v0 v1 v2 v3 hp v5 v6 v7

private theorem clause359 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause356 P h v0 v1 hp v4 v6
  · exact clause358 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause360 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause351 P h v0 v1 v4 hp v5
  · exact clause359 P h v0 v1 v2 v3 v4 hp v5

private theorem clause361 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause342 P h v0 v1 hp v3 v4
  · exact clause360 P h v0 v1 hp v2 v3 v4

private theorem clause362 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause361 P h v0 v1 hp v2 v3

private theorem clause363 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause49 P h v0 v2 v1 v3 v4 hp
  · exact clause11 P h v2 v3 hp

private theorem clause364 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause363 P h v0 v1 hp v2 v3

private theorem clause365 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 1 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause122 P h v2 hp
  · exact clause54 P h v1 v0 hp

private theorem clause366 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause365 P h v3 v4 hp
  · exact clause48 P h v0 v2 v1 v4 v5 hp

private theorem clause367 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause366 P h v0 v1 v2 hp v3 v4
  · exact clause6 P h v2 hp v3

private theorem clause368 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause367 P h v0 v1 v2 hp v3
  · exact clause364 P h v0 v1 hp v3

private theorem clause369 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause368 P h v0 v1 hp v2

private theorem clause370 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause39 P h v0 hp v1 v2 v3 v4
  · exact clause369 P h hp v2 v4

private theorem clause371 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause370 P h v2 v3 v4 v6 hp
  · exact clause362 P h v0 v1 v5 hp

private theorem clause372 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause17 P h v0 hp v1 v2 v4 v5
  · exact clause371 P h v0 v1 hp v2 v3 v4 v5

private theorem clause373 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause31 P h hp v3 v2 v4 v6 v7
  · exact clause20 P h v0 hp v1 v2 v5 v6

private theorem clause374 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause373 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause369 P h hp v3 v6

private theorem clause375 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause374 P h v0 v1 hp v2 v3 v4 v5
  · exact clause372 P h v0 v1 hp v2 v3 v4

private theorem clause376 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause375 P h v0 v1 v2 v3 v4 hp
  · exact clause362 P h v0 v1 v3 hp

private theorem clause377 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause16 P h v0 hp v1 v2 v5 v6
  · exact clause37 P h hp v3 v2 v4 v6 v7

private theorem clause378 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause377 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause369 P h hp v3 v6

private theorem clause379 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause378 P h v0 v1 v2 v3 v4 hp v5
  · exact clause376 P h v0 v1 v3 v4 hp

private theorem clause380 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause379 P h v0 v1 v2 v3 v4 hp
  · exact clause362 P h v0 v1 v4 hp

private theorem clause381 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause33 P h hp v3 v2 v4 v6 v7
  · exact clause21 P h v0 hp v1 v2 v5 v6

private theorem clause382 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause381 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause369 P h hp v3 v6

private theorem clause383 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause380 P h v0 v1 hp v2 v3
  · exact clause382 P h v0 v1 hp v2 v3 v4 v5

private theorem clause384 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause383 P h v0 v1 v2 v3 hp v4
  · exact clause376 P h v0 v1 v2 v3 hp

private theorem clause385 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause384 P h v0 v1 v2 v3 hp
  · exact clause362 P h v0 v1 v3 hp

private theorem clause386 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 10 1 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause122 P h v2 hp
  · exact clause54 P h v1 v0 hp

private theorem clause387 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause386 P h v3 v4 hp
  · exact clause42 P h v0 v2 v1 v4 v5 hp

private theorem clause388 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause387 P h v0 v1 v2 hp v3 v4
  · exact clause6 P h v2 hp v3

private theorem clause389 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 2 = false) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause388 P h v0 v1 hp v2 v3

private theorem clause390 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause43 P h v0 v2 v1 v3 v4 hp
  · exact clause11 P h v2 v3 hp

private theorem clause391 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause389 P h v0 v1 hp v3
  · exact clause390 P h v0 v1 v2 hp v3

private theorem clause392 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause391 P h v0 v1 hp v2

private theorem clause393 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause117 P h v2 v4 hp v3 v0 v1
  · exact clause118 P h v2 v4 hp v3 v0

private theorem clause394 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause393 P h v0 v1 v2 v3 hp
  · exact clause116 P h v2 hp v3 v0

private theorem clause395 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 2 3
  · exact clause394 P h v0 hp v1 v3
  · exact clause95 P h hp v2 v3

private theorem clause396 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause92 P h v1 v3 v0 v2 hp v5
  · exact clause395 P h v1 v4 v5 hp

private theorem clause397 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause396 P h v0 v1 v2 v3 v4 hp
  · exact clause54 P h v3 v2 hp

private theorem clause398 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause397 P h v0 v1 hp v3 v4
  · exact clause6 P h v2 hp v3

private theorem clause399 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause398 P h v1 v2 v3 hp v4
  · exact clause207 P h v0 v2 hp

private theorem clause400 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause399 P h v0 hp v1 v2 v3
  · exact clause5 P h v0 hp v1

private theorem clause401 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause392 P h hp v0 v2
  · exact clause400 P h hp v0 v1 v2

private theorem clause402 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause401 P h hp v2 v4
  · exact clause385 P h v0 v1 hp v3

private theorem clause403 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause402 P h v0 v1 v2 v3 hp
  · exact clause362 P h v0 v1 v3 hp

private theorem clause404 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause403 P h v0 v1 hp v2

private theorem clause405 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause117 P h v2 v4 hp v3 v0 v1
  · exact clause118 P h v2 v4 hp v3 v0

private theorem clause406 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause405 P h v0 v1 v2 v3 hp
  · exact clause116 P h v2 hp v3 v0

private theorem clause407 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 2 3
  · exact clause406 P h v0 hp v1 v3
  · exact clause95 P h hp v2 v3

private theorem clause408 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause92 P h v1 v3 v0 v2 hp v5
  · exact clause407 P h v1 v4 v5 hp

private theorem clause409 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause408 P h v0 v1 v2 v3 v4 hp
  · exact clause54 P h v3 v2 hp

private theorem clause410 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause409 P h v0 v1 hp v3 v4
  · exact clause6 P h v2 hp v3

private theorem clause411 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause410 P h v1 v2 v3 v4 hp
  · exact clause191 P h v0 v2 v3 hp

private theorem clause412 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) : False := by
  cases hp : P.lt 10 0 2
  · exact clause411 P h v0 v1 v2 v3 hp
  · exact clause207 P h v0 v2 hp

private theorem clause413 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) : False := by
  cases hp : P.lt 9 1 2
  · exact clause412 P h v0 hp v1 v2
  · exact clause5 P h v0 hp v1

private theorem clause414 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause413 P h v0 v1 hp

private theorem clause415 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause325 P h v0 v1 hp v4 v5
  · exact clause81 P h v3 v4 v2 hp v6 v7

private theorem clause416 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause70 P h v1 v3 v0 v2 v5 hp
  · exact clause415 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause417 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause83 P h v3 v5 v2 v4 hp v7
  · exact clause71 P h v1 v3 v0 v2 v6 hp

private theorem clause418 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause416 P h v0 v1 hp v2 v4 v5 v6
  · exact clause417 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause419 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause325 P h v0 v1 hp v3 v4
  · exact clause418 P h v0 v1 v2 hp v3 v4 v5

private theorem clause420 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause74 P h v1 v2 v0 hp v5 v6
  · exact clause91 P h v2 v4 hp v3 v6 v7

private theorem clause421 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause419 P h v0 v1 hp v3 v4 v6
  · exact clause420 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause422 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause319 P h v0 v1 hp v2 v3 v4
  · exact clause421 P h v0 v1 hp v2 v3 v4 v5

private theorem clause423 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause89 P h v2 v4 hp v3 v6 v7
  · exact clause75 P h v1 v2 v0 hp v5 v6

private theorem clause424 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause423 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause422 P h v0 v1 v4 v5 hp v6

private theorem clause425 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause419 P h v0 v1 hp v3 v4 v5
  · exact clause424 P h v0 v1 hp v2 v3 v4 v5

private theorem clause426 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause325 P h v0 v1 hp v2 v3
  · exact clause425 P h v0 v1 hp v2 v3 v4

private theorem clause427 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause404 P h hp v1 v2
  · exact clause326 P h hp v0 v1 v2 v3

private theorem clause428 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 1 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause112 P h v1 v3 v2 hp v0
  · exact clause314 P h hp v0 v1

private theorem clause429 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause114 P h v2 v3 hp v0 v1
  · exact clause428 P h v1 v2 hp v3

private theorem clause430 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause429 P h v0 v1 hp v2
  · exact clause427 P h v0 v1 hp v2

private theorem clause431 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause430 P h v2 v3 hp
  · exact clause426 P h v0 v1 v3 v4 hp

private theorem clause432 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause325 P h v0 v1 hp v2 v3
  · exact clause431 P h v0 v1 hp v2 v3

private theorem clause433 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause85 P h v2 v4 hp v3 v6 v7
  · exact clause75 P h v1 v2 v0 hp v5 v6

private theorem clause434 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause433 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause432 P h v0 v1 hp v4

private theorem clause435 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause74 P h v1 v2 v0 hp v5 v6
  · exact clause87 P h v2 v4 hp v3 v6 v7

private theorem clause436 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause434 P h v0 v1 v2 v3 v5 hp v6
  · exact clause435 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause437 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause436 P h v0 v1 v2 v3 hp v4 v5
  · exact clause432 P h v0 v1 hp v4

private theorem clause438 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause79 P h v3 v5 v2 v4 hp v7
  · exact clause71 P h v1 v3 v0 v2 v6 hp

private theorem clause439 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause438 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause437 P h v0 v1 hp v3 v5 v6

private theorem clause440 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause439 P h v0 v1 v2 v3 hp v4 v5
  · exact clause432 P h v0 v1 hp v4

private theorem clause441 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause70 P h v1 v3 v0 v2 v6 hp
  · exact clause77 P h v3 v5 v2 v4 hp v7

private theorem clause442 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause441 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause440 P h v0 v1 hp v3 v5 v6

private theorem clause443 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause442 P h v0 v1 hp v2 v3 v4 v5
  · exact clause437 P h v0 v1 hp v2 v4 v5

private theorem clause444 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause443 P h v0 v1 v2 hp v3 v4
  · exact clause432 P h v0 v1 hp v3

private theorem clause445 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause369 P h v2 v3 hp
  · exact clause35 P h v0 v2 v1 v3 v4 hp

private theorem clause446 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause445 P h hp v2 v3 v4 v6
  · exact clause19 P h v0 hp v1 v2 v5 v6

private theorem clause447 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause414 P h v3 hp
  · exact clause446 P h v0 v1 v2 v3 hp v4 v5

private theorem clause448 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause14 P h v0 hp v1 v2 v5 v6
  · exact clause40 P h hp v3 v2 v4 v6 v7

private theorem clause449 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause369 P h v3 v4 hp
  · exact clause448 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause450 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause449 P h v0 v1 hp v2 v3 v4 v5
  · exact clause447 P h v0 v1 hp v2 v4 v5

private theorem clause451 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause414 P h v2 hp
  · exact clause450 P h v0 v1 v2 hp v3 v4

private theorem clause452 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause34 P h hp v3 v2 v4 v6 v7
  · exact clause18 P h v0 hp v1 v2 v5 v6

private theorem clause453 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause369 P h v3 v4 hp
  · exact clause452 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause454 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause451 P h v0 v1 v3 v5 hp
  · exact clause453 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause455 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause414 P h v3 hp
  · exact clause454 P h v0 v1 v2 v3 hp v4

private theorem clause456 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause15 P h v0 hp v1 v2 v5 v6
  · exact clause41 P h hp v3 v2 v4 v6 v7

private theorem clause457 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause369 P h v3 v4 hp
  · exact clause456 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause458 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause455 P h v0 v1 hp v2 v4
  · exact clause457 P h v0 v1 hp v2 v3 v4 v5

private theorem clause459 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause451 P h v0 v1 v2 v4 hp
  · exact clause458 P h v0 v1 v2 v3 v4 hp

private theorem clause460 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause414 P h v2 hp
  · exact clause459 P h v0 v1 v2 hp v3

private theorem clause461 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause45 P h v0 v2 v1 v3 v4 hp
  · exact clause11 P h v2 v3 hp

private theorem clause462 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause338 P h v0 v1 hp v3
  · exact clause461 P h v0 v1 v2 hp v3

private theorem clause463 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause197 P h hp
  · exact clause462 P h v0 v1 hp v2

private theorem clause464 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause39 P h v0 v2 v1 v3 v4 hp
  · exact clause463 P h v2 v3 hp

private theorem clause465 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause464 P h v2 v3 hp v4 v6
  · exact clause460 P h v0 v1 hp v5

private theorem clause466 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause15 P h v0 hp v1 v2 v4 v5
  · exact clause465 P h v0 v1 hp v2 v3 v4 v5

private theorem clause467 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause33 P h hp v3 v2 v4 v6 v7
  · exact clause19 P h v0 hp v1 v2 v5 v6

private theorem clause468 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause467 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause463 P h v3 v4 hp

private theorem clause469 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause468 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause466 P h v0 v1 v2 v4 v5 hp

private theorem clause470 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause469 P h v0 v1 v2 hp v3 v4
  · exact clause460 P h v0 v1 hp v4

private theorem clause471 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause14 P h v0 hp v1 v2 v5 v6
  · exact clause37 P h hp v3 v2 v4 v6 v7

private theorem clause472 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause471 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause463 P h v3 v4 hp

private theorem clause473 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause472 P h v0 v1 hp v2 v3 v4 v5
  · exact clause470 P h v0 v1 hp v3 v4

private theorem clause474 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause473 P h v0 v1 hp v2 v3 v4
  · exact clause451 P h v0 v1 hp v3 v4

private theorem clause475 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause31 P h hp v3 v2 v4 v6 v7
  · exact clause18 P h v0 hp v1 v2 v5 v6

private theorem clause476 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause475 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause463 P h v3 v4 hp

private theorem clause477 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause474 P h v0 v1 v4 v5 hp
  · exact clause476 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause478 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause477 P h v0 v1 hp v2 v3 v4
  · exact clause470 P h v0 v1 hp v3 v4

private theorem clause479 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause478 P h v0 v1 hp v2 v3
  · exact clause460 P h v0 v1 hp v3

private theorem clause480 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause392 P h v2 v3 hp
  · exact clause30 P h v0 v2 v1 v3 v4 hp

private theorem clause481 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause480 P h hp v2 v3 v4 v6
  · exact clause18 P h v0 hp v1 v2 v5 v6

private theorem clause482 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause481 P h v0 v1 v2 v3 hp v4 v5
  · exact clause479 P h v0 v1 hp v4

private theorem clause483 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause482 P h v0 v1 v2 hp v3 v4
  · exact clause460 P h v0 v1 hp v3

private theorem clause484 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause15 P h v0 hp v1 v2 v5 v6
  · exact clause38 P h hp v3 v2 v4 v6 v7

private theorem clause485 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause392 P h v3 v4 hp
  · exact clause484 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause486 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause483 P h v0 v1 hp v4 v5
  · exact clause485 P h v0 v1 hp v2 v3 v4 v5

private theorem clause487 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause486 P h v0 v1 v2 hp v3 v4
  · exact clause479 P h v0 v1 hp v3

private theorem clause488 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause487 P h v0 v1 hp v2 v3
  · exact clause460 P h v0 v1 hp v2

private theorem clause489 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause32 P h hp v3 v2 v4 v6 v7
  · exact clause19 P h v0 hp v1 v2 v5 v6

private theorem clause490 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause392 P h v3 v4 hp
  · exact clause489 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause491 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause490 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause488 P h v0 v1 v5 hp

private theorem clause492 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause491 P h v0 v1 v2 v3 hp v4
  · exact clause470 P h v0 v1 v2 hp v4

private theorem clause493 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause492 P h v0 v1 v2 hp v3
  · exact clause460 P h v0 v1 hp v3

private theorem clause494 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause14 P h v0 hp v1 v2 v5 v6
  · exact clause36 P h hp v3 v2 v4 v6 v7

private theorem clause495 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause392 P h v3 v4 hp
  · exact clause494 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause496 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause495 P h v0 v1 hp v2 v3 v4 v5
  · exact clause493 P h v0 v1 hp v4

private theorem clause497 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause496 P h v0 v1 v2 v3 v4 hp
  · exact clause488 P h v0 v1 v4 hp

private theorem clause498 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause497 P h v0 v1 v2 hp v3
  · exact clause479 P h v0 v1 hp v3

private theorem clause499 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause498 P h v0 v1 hp v2
  · exact clause460 P h v0 v1 hp v2

private theorem clause500 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause115 P h v3 hp v0 v4 v1
  · exact clause113 P h v3 v4 hp v0 v2

private theorem clause501 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause499 P h hp v1 v2
  · exact clause500 P h hp v0 v1 v2 v3

private theorem clause502 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause22 P h v0 hp v1 v2 v5 v6
  · exact clause36 P h hp v3 v2 v4 v6 v7

private theorem clause503 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause502 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause414 P h hp v3

private theorem clause504 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause32 P h hp v3 v2 v4 v6 v7
  · exact clause27 P h v0 hp v1 v2 v5 v6

private theorem clause505 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause503 P h v0 v1 hp v3 v4 v5 v6
  · exact clause504 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause506 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause505 P h v0 v1 hp v2 v3 v4 v5
  · exact clause414 P h hp v2

private theorem clause507 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause23 P h v0 hp v1 v2 v5 v6
  · exact clause38 P h hp v3 v2 v4 v6 v7

private theorem clause508 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause506 P h v0 v1 v4 v5 hp v6
  · exact clause507 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause509 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause508 P h v0 v1 v2 hp v3 v4 v5
  · exact clause414 P h hp v3

private theorem clause510 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause30 P h hp v3 v2 v4 v6 v7
  · exact clause26 P h v0 hp v1 v2 v5 v6

private theorem clause511 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause510 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause509 P h v0 v1 hp v3 v4 v6

private theorem clause512 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause506 P h v0 v1 v3 v4 hp v5
  · exact clause511 P h v0 v1 v2 v3 v4 hp v5

private theorem clause513 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause512 P h v0 v1 hp v2 v3 v4
  · exact clause414 P h hp v2

private theorem clause514 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause463 P h hp v2 v4
  · exact clause34 P h v0 hp v1 v2 v3 v4

private theorem clause515 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause514 P h hp v2 v3 v5 v6
  · exact clause26 P h v0 hp v1 v2 v4 v5

private theorem clause516 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause513 P h v0 v1 hp v3 v5
  · exact clause515 P h v0 v1 v2 hp v3 v4 v5

private theorem clause517 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause22 P h v0 hp v1 v2 v5 v6
  · exact clause40 P h hp v3 v2 v4 v6 v7

private theorem clause518 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause463 P h hp v3 v6
  · exact clause517 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause519 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause518 P h v0 v1 v2 v3 v4 hp v5
  · exact clause516 P h v0 v1 v2 v4 hp v5

private theorem clause520 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause513 P h v0 v1 hp v3 v4
  · exact clause519 P h v0 v1 v2 hp v3 v4

private theorem clause521 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause35 P h hp v3 v2 v4 v6 v7
  · exact clause27 P h v0 hp v1 v2 v5 v6

private theorem clause522 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause463 P h hp v3 v6
  · exact clause521 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause523 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause520 P h v0 v1 hp v3 v5
  · exact clause522 P h v0 v1 hp v2 v3 v4 v5

private theorem clause524 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause506 P h v0 v1 hp v2 v3 v4
  · exact clause523 P h v0 v1 hp v2 v3 v4

private theorem clause525 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause23 P h v0 hp v1 v2 v5 v6
  · exact clause41 P h hp v3 v2 v4 v6 v7

private theorem clause526 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause463 P h hp v3 v6
  · exact clause525 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause527 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause524 P h v0 v1 v4 hp v5
  · exact clause526 P h v0 v1 v2 v3 v4 hp v5

private theorem clause528 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause520 P h v0 v1 hp v3 v4
  · exact clause527 P h v0 v1 hp v2 v3 v4

private theorem clause529 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause513 P h v0 v1 hp v2 v3
  · exact clause528 P h v0 v1 hp v2 v3

private theorem clause530 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause110 P h v3 v4 v2 hp v0 v1
  · exact clause108 P h v3 v4 v2 hp v0 v1

private theorem clause531 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause499 P h v0 v2 hp
  · exact clause530 P h v0 v1 v2 hp v3

private theorem clause532 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause414 P h v0 hp
  · exact clause369 P h v0 hp v1

private theorem clause533 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause392 P h v2 hp v4
  · exact clause39 P h v0 v2 v1 hp v3 v4

private theorem clause534 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 0 8 = -1) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause533 P h v0 v1 hp v2 v3
  · exact clause532 P h hp v3

private theorem clause535 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause534 P h v2 v3 v5 hp
  · exact clause529 P h v0 v1 v4 hp

private theorem clause536 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause23 P h v0 hp v1 v2 v3 v4
  · exact clause535 P h v0 v1 hp v2 v3 v4

private theorem clause537 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause392 P h v2 hp v4
  · exact clause31 P h v0 v2 v1 hp v3 v4

private theorem clause538 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause537 P h hp v2 v3 v5 v6
  · exact clause26 P h v0 hp v1 v2 v4 v5

private theorem clause539 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause538 P h v0 v1 v2 hp v3 v4 v5
  · exact clause532 P h hp v5

private theorem clause540 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause539 P h v0 v1 hp v2 v3 v4
  · exact clause536 P h v0 v1 hp v2 v3

private theorem clause541 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause540 P h v0 v1 v2 v3 hp
  · exact clause529 P h v0 v1 v2 hp

private theorem clause542 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause392 P h v2 hp v4
  · exact clause37 P h v0 v2 v1 hp v3 v4

private theorem clause543 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause22 P h v0 hp v1 v2 v4 v5
  · exact clause542 P h hp v2 v3 v5 v6

private theorem clause544 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause543 P h v0 v1 v2 hp v3 v4 v5
  · exact clause532 P h hp v5

private theorem clause545 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause544 P h v0 v1 v2 v3 hp v4
  · exact clause541 P h v0 v1 v3 hp

private theorem clause546 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause545 P h v0 v1 v2 v3 hp
  · exact clause529 P h v0 v1 v3 hp

private theorem clause547 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause392 P h v2 hp v4
  · exact clause33 P h v0 v2 v1 hp v3 v4

private theorem clause548 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause547 P h hp v2 v3 v5 v6
  · exact clause27 P h v0 hp v1 v2 v4 v5

private theorem clause549 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause548 P h v0 v1 v2 hp v3 v4 v5
  · exact clause532 P h hp v5

private theorem clause550 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause546 P h v0 v1 hp v2
  · exact clause549 P h v0 v1 hp v2 v3 v4

private theorem clause551 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause550 P h v0 v1 v2 hp v3
  · exact clause541 P h v0 v1 v2 hp

private theorem clause552 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause551 P h v0 v1 v2 hp
  · exact clause529 P h v0 v1 v2 hp

private theorem clause553 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause531 P h hp v0 v1 v3
  · exact clause552 P h hp v1 v2

private theorem clause554 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause501 P h v0 v1 hp v2
  · exact clause553 P h v0 v1 hp v2

private theorem clause555 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause554 P h hp v2 v4
  · exact clause444 P h v0 v1 hp v3 v4

private theorem clause556 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause555 P h v0 v1 hp v2 v3
  · exact clause432 P h v0 v1 hp v2

private theorem clause557 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause33 P h hp v3 v2 v4 v6 v7
  · exact clause27 P h v0 hp v1 v2 v5 v6

private theorem clause558 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause546 P h v0 v1 hp v4
  · exact clause557 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause559 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause558 P h v0 v1 v2 v3 v4 hp v5
  · exact clause541 P h v0 v1 v4 hp

private theorem clause560 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause392 P h v2 hp v4
  · exact clause559 P h v0 v1 v2 hp v3 v4

private theorem clause561 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause556 P h v0 v1 v6 hp
  · exact clause76 P h v3 v5 v2 v4 v7 hp

private theorem clause562 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause561 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause319 P h v0 v1 v4 hp v5 v6

private theorem clause563 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause562 P h v0 v1 hp v2 v3 v4 v5
  · exact clause71 P h v1 v2 v0 hp v4 v5

private theorem clause564 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause70 P h v1 v2 v0 hp v5 v6
  · exact clause78 P h v2 v4 hp v3 v6 v7

private theorem clause565 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause564 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause563 P h v0 v1 v2 v3 v5 hp

private theorem clause566 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause556 P h v0 v1 v5 hp
  · exact clause565 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause567 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause566 P h v0 v1 v2 v3 hp v4
  · exact clause325 P h v0 v1 v3 hp v4

private theorem clause568 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause84 P h v3 v5 v2 v4 hp v7
  · exact clause74 P h v1 v3 v0 v2 v6 hp

private theorem clause569 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause567 P h v0 v1 hp v3 v5
  · exact clause568 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause570 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause556 P h v0 v1 v5 hp
  · exact clause569 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause571 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause570 P h v0 v1 v2 v3 hp v4
  · exact clause325 P h v0 v1 v3 hp v4

private theorem clause572 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause75 P h v1 v3 v0 v2 v6 hp
  · exact clause86 P h v3 v5 v2 v4 hp v7

private theorem clause573 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause571 P h v0 v1 hp v3 v5
  · exact clause572 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause574 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause567 P h v0 v1 hp v2 v4
  · exact clause573 P h v0 v1 hp v2 v3 v4 v5

private theorem clause575 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause556 P h v0 v1 v4 hp
  · exact clause574 P h v0 v1 v2 v3 v4 hp

private theorem clause576 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause575 P h v0 v1 v2 hp v3
  · exact clause432 P h v0 v1 hp v3

private theorem clause577 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause499 P h v0 v2 hp
  · exact clause174 P h v1 v2 hp v3

private theorem clause578 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause577 P h hp v0 v1 v2
  · exact clause3 P h hp v0 v1

private theorem clause579 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause576 P h v0 v1 hp v3
  · exact clause578 P h hp v2 v4

private theorem clause580 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause556 P h v0 v1 v3 hp
  · exact clause579 P h v0 v1 v2 v3 hp

private theorem clause581 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause580 P h v0 v1 hp v2
  · exact clause432 P h v0 v1 hp v2

private theorem clause582 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause581 P h v0 v1 hp
  · exact clause248 P h v0 v1 v2 hp

private theorem clause583 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause102 P h v0 hp v3 v5 v1 v6
  · exact clause94 P h v2 v4 v5 hp

private theorem clause584 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause583 P h hp v0 v2 v3 v4 v5 v6
  · exact clause103 P h hp v3 v6 v1

private theorem clause585 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause100 P h v2 v5 v1 v4 v0 hp
  · exact clause584 P h v0 v1 hp v2 v3 v4 v5

private theorem clause586 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause585 P h v0 hp v1 v2 v3 v4
  · exact clause101 P h v1 v4 hp v3 v0

private theorem clause587 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause586 P h v0 v1 v2 v3 hp
  · exact clause184 P h v0 v2 v3 hp

private theorem clause588 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause587 P h v3 hp v5 v6
  · exact clause13 P h v0 v2 v1 v3 v4 hp

private theorem clause589 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 1 = false) (v4 : P.lt 5 1 2 = true) (v5 : P.lt 5 0 2 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause61 P h v2 v5 v1 v4 v7 hp
  · exact clause588 P h v0 v2 v3 v5 v6 v7 hp

private theorem clause590 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.lt 5 0 2 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause589 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause9 P h hp v1 v5

private theorem clause591 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause590 P h v0 v1 hp v2 v3 v4 v5
  · exact clause2 P h hp v2 v3

private theorem clause592 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause98 P h v3 v4 hp
  · exact clause591 P h v0 hp v1 v2 v3 v4

private theorem clause593 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause592 P h v0 v1 hp v2 v3
  · exact clause582 P h v1 hp v3

private theorem clause594 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause593 P h v0 v1 hp v2
  · exact clause96 P h hp v2

private theorem clause595 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause270 P h hp
  · exact clause594 P h hp v0 v1

private theorem clause596 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause101 P h v2 hp v1 v3 v0
  · exact clause99 P h v2 hp v3 v0

private theorem clause597 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause50 P h hp v1 v2
  · exact clause596 P h v0 hp v2 v3

private theorem clause598 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause597 P h v3 v4 hp v5
  · exact clause12 P h v0 v2 v1 v3 v4 hp

private theorem clause599 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause8 P h v0 v1 hp
  · exact clause598 P h v0 v1 v2 v3 hp v4

private theorem clause600 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 1 = false) (v4 : P.lt 5 1 2 = true) (v5 : P.lt 5 0 2 = false) (v6 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause57 P h v2 v5 v1 v4 v6 hp
  · exact clause599 P h v0 v2 v3 v5 hp

private theorem clause601 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.lt 5 0 2 = false) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause600 P h hp v0 v1 v2 v3 v4 v5
  · exact clause0 P h hp v0 v1

private theorem clause602 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause601 P h v0 hp v1 v2 v3 v4
  · exact clause53 P h hp v0 v4

private theorem clause603 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 5 0 2 = false) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause602 P h v0 v1 v2 v3 hp
  · exact clause595 P h v2 hp

private theorem clause604 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) : False := by
  cases hp : P.lt 5 0 1
  · exact clause603 P h v0 hp v1 v2
  · exact clause2 P h hp v1 v2

private theorem clause605 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) : False := by
  cases hp : P.lt 4 1 2
  · exact clause270 P h hp
  · exact clause604 P h hp v0 v1

private theorem clause606 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause499 P h v0 v2 hp
  · exact clause174 P h v1 v2 hp v3

private theorem clause607 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause606 P h hp v0 v1 v2
  · exact clause3 P h hp v0 v1

private theorem clause608 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause576 P h v0 v1 hp v3
  · exact clause607 P h hp v2 v4

private theorem clause609 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause556 P h v0 v1 v3 hp
  · exact clause608 P h v0 v1 v2 v3 hp

private theorem clause610 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause609 P h v0 v1 hp v2
  · exact clause432 P h v0 v1 hp v2

private theorem clause611 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause610 P h v0 v1 hp
  · exact clause254 P h v0 v1 hp

private theorem clause612 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) : False := by
  cases hp : P.lt 5 0 2
  · exact clause605 P h v0 hp
  · exact clause611 P h v0 hp

private theorem clause613 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause499 P h v0 v2 hp
  · exact clause174 P h v1 v2 hp v3

private theorem clause614 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause613 P h hp v0 v1 v2
  · exact clause3 P h hp v0 v1

private theorem clause615 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause84 P h v2 v4 hp v3 v6 v7
  · exact clause73 P h v1 v2 v0 hp v5 v6

private theorem clause616 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause615 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause186 P h v0 v1 v3 v4 v5 hp v6

private theorem clause617 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause616 P h v0 v1 v2 v3 v4 hp v5

private theorem clause618 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause617 P h v0 v1 v2 hp v3 v4
  · exact clause614 P h hp v3 v4

private theorem clause619 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause618 P h hp v0 v1 v2 v3
  · exact clause612 P h hp

private theorem clause620 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause68 P h v1 v2 v0 hp v5 v6
  · exact clause78 P h v2 v4 hp v3 v6 v7

private theorem clause621 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause620 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause134 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause622 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause621 P h v0 v1 v2 v3 v4 hp v5

private theorem clause623 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause622 P h v0 v1 hp v2 v3 v4
  · exact clause619 P h v1 hp v3 v4

private theorem clause624 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause623 P h v0 v1 hp v2 v3
  · exact clause614 P h hp v2 v3

private theorem clause625 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause624 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause626 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause560 P h v0 v1 hp v2 v3
  · exact clause532 P h hp v3

private theorem clause627 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause626 P h v0 v1 v2 hp
  · exact clause529 P h v0 v1 v2 hp

private theorem clause628 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause531 P h hp v0 v1 v3
  · exact clause627 P h hp v1 v2

private theorem clause629 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause501 P h v0 v1 hp v2
  · exact clause628 P h v0 v1 hp v2

private theorem clause630 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause68 P h v1 v2 v0 hp v5 v6
  · exact clause79 P h v2 v4 hp v3 v6 v7

private theorem clause631 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause629 P h hp v3 v6
  · exact clause630 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause632 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause631 P h v0 v1 v2 v3 hp v4 v5

private theorem clause633 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause632 P h v0 v1 v2 v3 v4 hp
  · exact clause625 P h v1 v3 hp

private theorem clause634 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause633 P h hp v0 v1 v2 v3
  · exact clause612 P h hp

private theorem clause635 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause77 P h v2 v4 hp v3 v6 v7
  · exact clause69 P h v1 v2 v0 hp v5 v6

private theorem clause636 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause629 P h hp v3 v6
  · exact clause635 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause637 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause636 P h v0 v1 v2 v3 hp v4 v5

private theorem clause638 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause634 P h v1 v2 v3 hp
  · exact clause637 P h v0 v1 v2 v3 hp v4

private theorem clause639 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause638 P h v0 v1 v2 v3 hp
  · exact clause625 P h v1 v3 hp

private theorem clause640 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) : False := by
  cases hp : P.lt 5 1 2
  · exact clause639 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause641 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v3 v5 v2 v4 hp v7
  · exact clause72 P h v1 v3 v0 v2 v6 hp

private theorem clause642 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause629 P h hp v4 v6
  · exact clause641 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause643 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause642 P h v0 v1 v2 v3 v4 hp v5

private theorem clause644 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause640 P h v1 hp v3
  · exact clause643 P h v0 v1 v2 hp v3 v4

private theorem clause645 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 0 2 = false) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause644 P h v0 v1 v2 v3 hp
  · exact clause625 P h v1 v3 hp

private theorem clause646 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 7 0 2 = false) : False := by
  cases hp : P.lt 5 1 2
  · exact clause645 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause647 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause73 P h v1 v3 v0 v2 v6 hp
  · exact clause87 P h v3 v5 v2 v4 hp v7

private theorem clause648 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause629 P h hp v4 v6
  · exact clause647 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause649 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause648 P h v0 v1 v2 v3 v4 hp v5

private theorem clause650 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause646 P h v1 hp v3
  · exact clause649 P h v0 v1 hp v2 v3 v4

private theorem clause651 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause640 P h v1 hp v2
  · exact clause650 P h v0 v1 hp v2 v3

private theorem clause652 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause651 P h v0 v1 v2 hp
  · exact clause625 P h v1 v2 hp

private theorem clause653 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 2 = false) : False := by
  cases hp : P.lt 5 1 2
  · exact clause652 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause654 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 1 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause112 P h v1 v3 v2 hp v0
  · exact clause314 P h hp v0 v1

private theorem clause655 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause114 P h v2 v3 hp v0 v1
  · exact clause654 P h v1 v2 hp v3

private theorem clause656 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause655 P h v0 v1 hp v2
  · exact clause427 P h v0 v1 hp v2

private theorem clause657 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause82 P h v3 v5 v2 v4 hp v7
  · exact clause69 P h v1 v3 v0 v2 v6 hp

private theorem clause658 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause657 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause259 P h v1 hp v3 v4 v5 v6

private theorem clause659 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause658 P h v0 v1 v2 hp v3 v4 v5
  · exact clause656 P h hp v3 v5

private theorem clause660 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause659 P h v0 v1 v2 v3 hp v4

private theorem clause661 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause653 P h v1 hp
  · exact clause660 P h v0 v1 v2 hp v3

private theorem clause662 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause661 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause663 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause68 P h v1 v3 v0 v2 v6 hp
  · exact clause80 P h v3 v5 v2 v4 hp v7

private theorem clause664 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause663 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause256 P h v1 v2 hp v3 v4 v5 v6

private theorem clause665 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause664 P h v0 v1 v2 hp v3 v4 v5
  · exact clause656 P h hp v3 v5

private theorem clause666 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause665 P h v0 v1 v2 v3 hp v4

private theorem clause667 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause666 P h v0 v1 hp v2 v3
  · exact clause662 P h v1 hp v3

private theorem clause668 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause653 P h v1 hp
  · exact clause667 P h v0 v1 hp v2

private theorem clause669 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause668 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause670 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause314 P h v0 v2 hp
  · exact clause169 P h v1 v2 hp v3

private theorem clause671 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause4 P h hp v0 v1
  · exact clause670 P h hp v0 v1 v2

private theorem clause672 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause68 P h v1 v2 v0 hp v5 v6
  · exact clause83 P h v2 v4 hp v3 v6 v7

private theorem clause673 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause671 P h hp v3 v6
  · exact clause672 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause674 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause673 P h v0 v1 v2 v3 hp v4 v5

private theorem clause675 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause669 P h v1 hp
  · exact clause674 P h v0 v1 v2 v3 v4 hp

private theorem clause676 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause653 P h v1 hp
  · exact clause675 P h v0 v1 v2 hp v3

private theorem clause677 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause676 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause678 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause81 P h v2 v4 hp v3 v6 v7
  · exact clause69 P h v1 v2 v0 hp v5 v6

private theorem clause679 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause671 P h hp v3 v6
  · exact clause678 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause680 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause679 P h v0 v1 v2 v3 hp v4 v5

private theorem clause681 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause677 P h v1 v2 hp
  · exact clause680 P h v0 v1 v2 v3 hp v4

private theorem clause682 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause669 P h v1 hp
  · exact clause681 P h v0 v1 v2 v3 hp

private theorem clause683 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) : False := by
  cases hp : P.lt 7 0 2
  · exact clause653 P h v1 hp
  · exact clause682 P h v0 v1 v2 hp

private theorem clause684 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) : False := by
  cases hp : P.lt 5 1 2
  · exact clause683 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause685 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause89 P h v2 v4 hp v3 v6 v7
  · exact clause73 P h v1 v2 v0 hp v5 v6

private theorem clause686 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause685 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause140 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause687 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause671 P h hp v3 v5
  · exact clause686 P h v0 v1 v2 hp v3 v4 v5

private theorem clause688 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause266 P h v0 v1 hp
  · exact clause687 P h v0 v1 v2 v3 hp v4

private theorem clause689 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause684 P h v1 hp
  · exact clause688 P h v0 v1 hp v2 v3

private theorem clause690 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = true) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause669 P h v1 hp
  · exact clause689 P h v0 v1 v2 hp

private theorem clause691 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) : False := by
  cases hp : P.lt 7 0 2
  · exact clause653 P h v1 hp
  · exact clause690 P h v0 v1 hp

private theorem clause692 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) : False := by
  cases hp : P.lt 5 1 2
  · exact clause691 P h hp v0
  · exact clause612 P h hp

private theorem clause693 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause56 P h hp v2 v0 v1 v3 v4
  · exact clause53 P h hp v0 v3

private theorem clause694 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause693 P h v0 v1 hp v2 v3
  · exact clause692 P h hp

private theorem clause695 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause694 P h v0 hp v1 v2
  · exact clause612 P h hp

private theorem clause696 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause270 P h hp
  · exact clause695 P h hp v0 v1

private theorem clause697 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause98 P h hp v1 v0
  · exact clause96 P h hp v1

private theorem clause698 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause697 P h hp v3
  · exact clause60 P h hp v2 v0 v1 v3 v4

private theorem clause699 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause696 P h hp v3
  · exact clause698 P h v0 v1 v2 hp v3

private theorem clause700 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause699 P h v0 v1 hp v2
  · exact clause692 P h hp

private theorem clause701 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause700 P h v0 hp v1
  · exact clause612 P h hp

private theorem clause702 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause270 P h hp
  · exact clause701 P h hp v0

private theorem clause703 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause67 P h v1 v3 v0 v2 v6 hp
  · exact clause91 P h v3 v5 v2 v4 hp v7

private theorem clause704 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause671 P h hp v4 v6
  · exact clause703 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause705 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause704 P h v0 v1 v2 v3 v4 hp v5
  · exact clause702 P h hp

private theorem clause706 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause705 P h v0 hp v1 v2 v3 v4
  · exact clause692 P h hp

private theorem clause707 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause706 P h hp v0 v1 v2 v3
  · exact clause612 P h hp

private theorem clause708 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause89 P h v3 v5 v2 v4 hp v7
  · exact clause66 P h v1 v3 v0 v2 v6 hp

private theorem clause709 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause708 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause707 P h hp v2 v4 v6

private theorem clause710 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause671 P h hp v3 v5
  · exact clause709 P h v0 v1 v2 hp v3 v4 v5

private theorem clause711 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause710 P h v0 v1 v2 v3 hp v4
  · exact clause702 P h hp

private theorem clause712 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause711 P h v0 hp v1 v2 v3
  · exact clause692 P h hp

private theorem clause713 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause712 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause714 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause64 P h v1 v2 v0 hp v5 v6
  · exact clause83 P h v2 v4 hp v3 v6 v7

private theorem clause715 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause714 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause713 P h hp v3 v6

private theorem clause716 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause671 P h hp v2 v5
  · exact clause715 P h v0 v1 hp v2 v3 v4 v5

private theorem clause717 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause716 P h v0 v1 v2 hp v3 v4
  · exact clause702 P h hp

private theorem clause718 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause717 P h v0 hp v1 v2 v3
  · exact clause692 P h hp

private theorem clause719 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause718 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause720 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause81 P h v2 v4 hp v3 v6 v7
  · exact clause65 P h v1 v2 v0 hp v5 v6

private theorem clause721 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause719 P h v4 hp v6
  · exact clause720 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause722 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause721 P h v0 v1 hp v2 v3 v4 v5
  · exact clause713 P h hp v3 v5

private theorem clause723 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause671 P h hp v2 v4
  · exact clause722 P h v0 v1 hp v2 v3 v4

private theorem clause724 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause723 P h v0 v1 v2 hp v3
  · exact clause702 P h hp

private theorem clause725 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause724 P h v0 hp v1 v2
  · exact clause692 P h hp

private theorem clause726 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause725 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause727 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause82 P h v1 v2 v0 hp v3 v4
  · exact clause656 P h hp v2 v4

private theorem clause728 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause727 P h v2 v3 v4 hp v6
  · exact clause65 P h v1 v3 v0 v2 v5 hp

private theorem clause729 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause728 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause726 P h v4 hp

private theorem clause730 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = true) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause729 P h v0 v1 v2 v3 v4 hp
  · exact clause702 P h hp

private theorem clause731 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) : False := by
  cases hp : P.lt 5 0 2
  · exact clause730 P h v0 hp v1 v2 v3
  · exact clause692 P h hp

private theorem clause732 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) : False := by
  cases hp : P.lt 5 1 2
  · exact clause731 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause733 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause64 P h v1 v3 v0 v2 v6 hp
  · exact clause80 P h v3 v5 v2 v4 hp v7

private theorem clause734 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause733 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause656 P h hp v4 v6

private theorem clause735 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause734 P h v0 v1 hp v2 v3 v4 v5
  · exact clause732 P h hp v2 v3

private theorem clause736 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause735 P h v0 v1 v2 v3 v4 hp
  · exact clause726 P h v3 hp

private theorem clause737 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause736 P h v0 v1 v2 v3 hp
  · exact clause702 P h hp

private theorem clause738 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) : False := by
  cases hp : P.lt 5 0 2
  · exact clause737 P h v0 hp v1 v2
  · exact clause692 P h hp

private theorem clause739 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) : False := by
  cases hp : P.lt 5 1 2
  · exact clause738 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause740 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause88 P h v2 v4 hp v3 v6 v7
  · exact clause67 P h v1 v2 v0 hp v5 v6

private theorem clause741 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause740 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause656 P h hp v3 v6

private theorem clause742 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause739 P h hp v2
  · exact clause741 P h v0 v1 hp v2 v3 v4 v5

private theorem clause743 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause742 P h v0 v1 v2 v3 v4 hp
  · exact clause726 P h v2 hp

private theorem clause744 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause743 P h v0 v1 v2 hp v3
  · exact clause702 P h hp

private theorem clause745 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause744 P h v0 hp v1 v2
  · exact clause692 P h hp

private theorem clause746 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause745 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause747 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause66 P h v1 v2 v0 hp v5 v6
  · exact clause90 P h v2 v4 hp v3 v6 v7

private theorem clause748 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause747 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause656 P h hp v3 v6

private theorem clause749 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause746 P h v3 hp
  · exact clause748 P h v0 v1 v2 v3 v4 hp v5

private theorem clause750 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause739 P h hp v2
  · exact clause749 P h v0 v1 hp v2 v3 v4

private theorem clause751 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause750 P h v0 v1 v2 v3 hp
  · exact clause726 P h v2 hp

private theorem clause752 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause751 P h v0 v1 v2 hp
  · exact clause702 P h hp

private theorem clause753 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 7 0 2 = true) : False := by
  cases hp : P.lt 5 0 2
  · exact clause752 P h v0 hp v1
  · exact clause692 P h hp

private theorem clause754 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) : False := by
  cases hp : P.lt 5 1 2
  · exact clause753 P h hp v0
  · exact clause612 P h hp

private theorem clause755 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause629 P h hp v2 v4
  · exact clause87 P h v1 v2 v0 hp v3 v4

private theorem clause756 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause67 P h v1 v3 v0 v2 v5 hp
  · exact clause755 P h v2 v3 v4 hp v6

private theorem clause757 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause756 P h v0 v1 v2 v3 hp v4 v5
  · exact clause754 P h hp

private theorem clause758 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause757 P h v0 v1 v2 v3 hp v4
  · exact clause702 P h hp

private theorem clause759 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause758 P h v0 hp v1 v2 v3
  · exact clause692 P h hp

private theorem clause760 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause759 P h hp v0 v1 v2
  · exact clause612 P h hp

private theorem clause761 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v3 v5 v2 v4 hp v7
  · exact clause66 P h v1 v3 v0 v2 v6 hp

private theorem clause762 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause629 P h hp v4 v6
  · exact clause761 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause763 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause762 P h v0 v1 hp v2 v3 v4 v5
  · exact clause760 P h hp v2 v5

private theorem clause764 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause763 P h v0 v1 v2 hp v3 v4
  · exact clause754 P h hp

private theorem clause765 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause764 P h v0 v1 v2 hp v3
  · exact clause702 P h hp

private theorem clause766 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause765 P h v0 hp v1 v2
  · exact clause692 P h hp

private theorem clause767 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause766 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause768 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause64 P h v1 v2 v0 hp v5 v6
  · exact clause79 P h v2 v4 hp v3 v6 v7

private theorem clause769 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause629 P h hp v3 v6
  · exact clause768 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause770 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause769 P h v0 v1 hp v2 v3 v4 v5
  · exact clause767 P h hp v5

private theorem clause771 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause770 P h v0 v1 hp v2 v3 v4
  · exact clause754 P h hp

private theorem clause772 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause771 P h v0 v1 hp v2 v3
  · exact clause702 P h hp

private theorem clause773 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause772 P h v0 hp v1 v2
  · exact clause692 P h hp

private theorem clause774 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 2 6 = 1) (v1 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause773 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause775 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause77 P h v2 v4 hp v3 v6 v7
  · exact clause65 P h v1 v2 v0 hp v5 v6

private theorem clause776 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause629 P h hp v3 v6
  · exact clause775 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause777 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause774 P h hp v5
  · exact clause776 P h v0 v1 v2 v3 v4 hp v5

private theorem clause778 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause777 P h v0 v1 hp v2 v3 v4
  · exact clause767 P h hp v4

private theorem clause779 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause778 P h v0 v1 hp v2 v3
  · exact clause754 P h hp

private theorem clause780 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause779 P h v0 v1 hp v2
  · exact clause702 P h hp

private theorem clause781 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause780 P h v0 hp v1
  · exact clause692 P h hp

private theorem clause782 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause781 P h hp v0
  · exact clause612 P h hp

private theorem clause783 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause78 P h v1 v2 v0 hp v3 v4
  · exact clause614 P h hp v2 v4

private theorem clause784 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause783 P h v2 v3 v4 hp v6
  · exact clause65 P h v1 v3 v0 v2 v5 hp

private theorem clause785 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause782 P h hp
  · exact clause784 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause786 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause785 P h v0 v1 v2 v3 hp v4
  · exact clause754 P h hp

private theorem clause787 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 6 0 2 = false) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause786 P h v0 v1 v2 v3 hp
  · exact clause702 P h hp

private theorem clause788 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) : False := by
  cases hp : P.lt 5 0 2
  · exact clause787 P h v0 hp v1 v2
  · exact clause692 P h hp

private theorem clause789 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) : False := by
  cases hp : P.lt 5 1 2
  · exact clause788 P h hp v0 v1
  · exact clause612 P h hp

private theorem clause790 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause64 P h v1 v3 v0 v2 v6 hp
  · exact clause76 P h v3 v5 v2 v4 hp v7

private theorem clause791 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause790 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause614 P h hp v4 v6

private theorem clause792 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause791 P h v0 v1 hp v2 v3 v4 v5
  · exact clause789 P h hp v2

private theorem clause793 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause782 P h hp
  · exact clause792 P h v0 v1 v2 v3 v4 hp

private theorem clause794 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause793 P h v0 v1 v2 hp v3
  · exact clause754 P h hp

private theorem clause795 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause794 P h v0 v1 v2 hp
  · exact clause702 P h hp

private theorem clause796 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 6 0 2 = false) : False := by
  cases hp : P.lt 5 0 2
  · exact clause795 P h v0 hp v1
  · exact clause692 P h hp

private theorem clause797 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) : False := by
  cases hp : P.lt 5 1 2
  · exact clause796 P h hp v0
  · exact clause612 P h hp

private theorem clause798 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause66 P h v1 v2 v0 hp v5 v6
  · exact clause86 P h v2 v4 hp v3 v6 v7

private theorem clause799 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause798 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause614 P h hp v3 v6

private theorem clause800 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause797 P h hp
  · exact clause799 P h v0 v1 hp v2 v3 v4 v5

private theorem clause801 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause782 P h hp
  · exact clause800 P h v0 v1 v2 v3 v4 hp

private theorem clause802 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause801 P h v0 v1 hp v2 v3
  · exact clause754 P h hp

private theorem clause803 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause802 P h v0 v1 hp v2
  · exact clause702 P h hp

private theorem clause804 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause803 P h v0 hp v1
  · exact clause692 P h hp

private theorem clause805 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause804 P h hp v0
  · exact clause612 P h hp

private theorem clause806 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause84 P h v2 v4 hp v3 v6 v7
  · exact clause67 P h v1 v2 v0 hp v5 v6

private theorem clause807 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause806 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause614 P h hp v3 v6

private theorem clause808 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause807 P h v0 v1 v2 v3 v4 hp v5
  · exact clause805 P h hp

private theorem clause809 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause797 P h hp
  · exact clause808 P h v0 v1 hp v2 v3 v4

private theorem clause810 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause782 P h hp
  · exact clause809 P h v0 v1 v2 v3 hp

private theorem clause811 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause810 P h v0 v1 hp v2
  · exact clause754 P h hp

private theorem clause812 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause811 P h v0 v1 hp
  · exact clause702 P h hp

private theorem clause813 (P : Pattern tenVertex10) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) : False := by
  cases hp : P.lt 5 0 2
  · exact clause812 P h v0 hp
  · exact clause692 P h hp

private theorem clause814 (P : Pattern tenVertex10) (h : Satisfies P)  : False := by
  cases hp : P.lt 5 1 2
  · exact clause813 P h hp
  · exact clause612 P h hp

theorem ten_vertex_case_10 (P : Pattern tenVertex10) : ¬ Satisfies P := by
  intro h
  exact clause814 P h
theorem ten_vertex_entry_10 : (instances 10)[10]? =
    some ("dumbbell_3_7_1_rot0", tenVertex10) := rfl

end Thrackle

#print axioms Thrackle.ten_vertex_case_10
#print axioms Thrackle.ten_vertex_entry_10
