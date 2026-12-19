import ThrackleFormula.Spec
namespace Thrackle
def tenVertex11 : Inst := ⟨10, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 3)], [(0, [0, 2, 3]), (3, [3, 10, 4])]⟩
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

private theorem clause0 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 5 0 3 = true) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) : False := by
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 9 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 10 1 2 = true) (v2 : P.lt 10 0 2 = false) : False := by
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 10 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.lt 10 0 2 = true) : False := by
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 10 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  have h993 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h993
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause8 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  have h993 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h993
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause9 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = -1) : False := by
  have h994 := k2Parity P 0 2 3 1 2 3 10 <|
    h.k2 0 (by decide) 2 3 1 2 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 10 (by decide)
  have equation := h994
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause10 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 10 0 2 = true) (v2 : P.sgn 0 10 = -1) : False := by
  have h994 := k2Parity P 0 2 3 1 2 3 10 <|
    h.k2 0 (by decide) 2 3 1 2 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 10 (by decide)
  have equation := h994
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause11 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause12 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause13 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause14 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause15 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause16 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause17 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause18 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause19 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause20 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause21 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause22 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause23 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause24 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause25 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause26 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause27 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause28 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause29 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have h997 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h997
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause30 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause31 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause32 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause33 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause34 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause35 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause36 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause37 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause38 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause39 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause40 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause41 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause42 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause43 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause44 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause45 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have h998 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h998
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause46 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause47 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause48 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause49 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause50 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause51 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause52 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause53 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause54 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause55 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause56 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause57 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause58 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause59 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause60 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause61 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause62 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause63 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause64 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause65 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause66 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause67 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause68 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause69 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause70 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause71 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause72 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause73 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause74 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 0 10 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause75 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 0 10 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause76 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 0 10 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause77 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 0 10 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause78 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 0 10 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause79 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 0 10 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause80 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) : False := by
  have h1002 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := h1002
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause81 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.lt 0 4 5 = false) : False := by
  have h1002 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have equation := h1002
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause82 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 3 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.lt 0 9 10 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause83 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 1 3 = -1) : False := by
  have h1035 := h.k1 1 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 3 (by decide)
  have equation := h1035
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0] at equation

private theorem clause84 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 1 2 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 10 = -1) : False := by
  have h1038 := k2Parity P 1 0 3 0 2 3 10 <|
    h.k2 1 (by decide) 0 3 0 2 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 10 (by decide)
  have equation := h1038
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause85 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.sgn 1 3 = 1) (v2 : P.sgn 1 10 = 1) : False := by
  have h1047 := k2Parity P 1 0 3 0 3 3 10 <|
    h.k2 1 (by decide) 0 3 0 3 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 3 (by decide)
  have rev2 := P.sgn_anti 1 10 (by decide)
  have equation := h1047
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause86 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  have h1098 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h1098
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause87 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 2 4 = 1) : False := by
  have h1098 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h1098
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause88 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.sgn 2 10 = -1) : False := by
  have h1099 := k2Parity P 2 1 3 0 1 3 10 <|
    h.k2 2 (by decide) 1 3 0 1 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 10 (by decide)
  have equation := h1099
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause89 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 10 1 2 = true) (v2 : P.sgn 2 10 = -1) : False := by
  have h1099 := k2Parity P 2 1 3 0 1 3 10 <|
    h.k2 2 (by decide) 1 3 0 1 3 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 10 (by decide)
  have equation := h1099
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause90 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause91 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause92 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause93 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = true) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = 1) (v5 : P.sgn 2 10 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause94 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) : False := by
  have h1107 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have equation := h1107
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause95 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 2 3 = true) (v1 : P.sgn 2 10 = 1) (v2 : P.sgn 2 9 = -1) : False := by
  have h1118 := k2Parity P 2 3 9 3 10 9 10 <|
    h.k2 2 (by decide) 3 9 3 10 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 9 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have equation := h1118
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause96 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = -1) : False := by
  have h1168 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have equation := h1168
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1] at equation

private theorem clause97 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 0 2 = true) : False := by
  have h1168 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h1168
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause98 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 4 0 2 = false) : False := by
  have h1168 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h1168
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause99 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 5 0 2 = true) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause100 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = true) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause101 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 0 2 = true) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause102 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 5 0 2 = false) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause103 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause104 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause105 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = 1) : False := by
  have h1211 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have equation := h1211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause106 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 0 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause107 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 3 9 = -1) (v2 : P.sgn 2 9 = -1) (v3 : P.lt 9 0 2 = false) : False := by
  have h1459 := h.k1 9 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 3 9 (by decide)
  have rev2 := P.sgn_anti 2 9 (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := h1459
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause108 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 3 9 = 1) (v2 : P.lt 9 0 3 = false) (v3 : P.sgn 2 9 = -1) (v4 : P.lt 9 0 2 = false) (v5 : P.lt 9 2 3 = false) : False := by
  have h1459 := h.k1 9 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 3 9 (by decide)
  have rev2 := P.not_lt 9 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 9 (by decide)
  have rev4 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 9 2 3 (by decide) (by decide) (by decide)
  have equation := h1459
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause109 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 3 9 = 1) (v2 : P.lt 9 0 3 = true) (v3 : P.sgn 2 9 = -1) (v4 : P.lt 9 0 2 = false) : False := by
  have h1459 := h.k1 9 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 3 9 (by decide)
  have rev2 := P.not_lt 9 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 9 (by decide)
  have rev4 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := h1459
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause110 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 2 9 = 1) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 1 9 = -1) (v4 : P.lt 9 1 2 = true) : False := by
  have h1461 := k2Parity P 9 0 1 0 2 0 1 <|
    h.k2 9 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 2 9 (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 9 (by decide)
  have rev4 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have equation := h1461
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause111 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 2 9 = 1) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 1 9 = 1) (v4 : P.lt 9 0 1 = false) : False := by
  have h1461 := k2Parity P 9 0 1 0 2 0 1 <|
    h.k2 9 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 2 9 (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 9 (by decide)
  have rev4 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have equation := h1461
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause112 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 3 9 = 1) (v3 : P.lt 9 0 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause113 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.sgn 2 10 = 1) : False := by
  have h1521 := h.k1 10 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 10 (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have equation := h1521
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex11,
    rev0, v0, rev1, v1] at equation

private theorem clause114 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause88 P h v1 hp v2
  · exact clause5 P h v0 hp v1

private theorem clause115 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause9 P h hp v0 v1
  · exact clause114 P h hp v0 v2

private theorem clause116 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 0 2 = true) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause6 P h v0 hp v1
  · exact clause89 P h v1 hp v2

private theorem clause117 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause116 P h hp v0 v2
  · exact clause10 P h hp v0 v1

private theorem clause118 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause115 P h hp v0 v1
  · exact clause117 P h hp v0 v1

private theorem clause119 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause13 P h hp v1 v0 v2 v3 v4
  · exact clause8 P h hp v0 v3

private theorem clause120 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause97 P h v1 hp v0
  · exact clause96 P h v1 hp

private theorem clause121 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause119 P h v0 v1 v2 hp v3
  · exact clause120 P h v0 hp

private theorem clause122 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause86 P h v1 hp v2
  · exact clause0 P h v0 hp v1

private theorem clause123 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause11 P h hp v1 v0 v2 v3 v4
  · exact clause122 P h hp v0 v5

private theorem clause124 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause123 P h hp v0 v1 v2 v3 v4
  · exact clause121 P h hp v0 v1 v3

private theorem clause125 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause124 P h v0 v1 v2 v3 hp
  · exact clause96 P h v2 hp

private theorem clause126 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause86 P h v1 hp v2
  · exact clause0 P h v0 hp v1

private theorem clause127 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause126 P h v0 v1 hp
  · exact clause98 P h v2 hp v1

private theorem clause128 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause7 P h hp v0 v1
  · exact clause127 P h hp v0 v1

private theorem clause129 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause128 P h v0 hp
  · exact clause125 P h v1 v2 hp v3

private theorem clause130 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause129 P h hp v0 v1 v2
  · exact clause121 P h hp v0 v1 v2

private theorem clause131 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause130 P h hp v0 v3
  · exact clause26 P h hp v1 v0 v2 v3 v4

private theorem clause132 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause86 P h v1 hp v2
  · exact clause0 P h v0 hp v1

private theorem clause133 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause132 P h v0 v1 hp
  · exact clause98 P h v2 hp v1

private theorem clause134 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause7 P h hp v0 v1
  · exact clause133 P h hp v0 v1

private theorem clause135 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause2 P h hp v2 v3
  · exact clause15 P h v0 hp v1 v3 v4 v5

private theorem clause136 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause135 P h v0 v2 hp v3 v4 v5
  · exact clause90 P h v2 v3 v1 hp v6 v7

private theorem clause137 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause136 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause0 P h hp v0 v1

private theorem clause138 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause86 P h v0 hp v4
  · exact clause137 P h hp v0 v1 v2 v3 v4 v5

private theorem clause139 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause138 P h v0 v1 v2 v3 hp v4
  · exact clause96 P h v2 hp

private theorem clause140 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause134 P h v0 hp
  · exact clause139 P h v0 v1 hp v2 v3

private theorem clause141 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause97 P h v1 hp v0
  · exact clause96 P h v1 hp

private theorem clause142 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause2 P h v2 hp v3
  · exact clause91 P h v1 v3 v0 hp v4 v5

private theorem clause143 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause87 P h v1 v0 hp
  · exact clause142 P h v0 v1 v2 v3 hp v4

private theorem clause144 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause143 P h v1 v2 hp v3 v6
  · exact clause17 P h v0 hp v2 v3 v4 v5

private theorem clause145 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause1 P h v0 hp v1
  · exact clause144 P h v0 hp v1 v2 v3 v4 v5

private theorem clause146 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause145 P h hp v0 v1 v2 v3 v4
  · exact clause8 P h hp v0 v2

private theorem clause147 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause146 P h v0 v1 hp v2 v3
  · exact clause141 P h v0 hp

private theorem clause148 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause140 P h hp v0 v1 v2
  · exact clause147 P h hp v0 v1 v2

private theorem clause149 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause40 P h v0 hp v1 v2 v5 v6
  · exact clause58 P h hp v3 v2 v4 v6 v7

private theorem clause150 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause52 P h hp v3 v2 v4 v6 v7
  · exact clause45 P h v0 hp v1 v2 v5 v6

private theorem clause151 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause149 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause150 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause152 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause62 P h hp v3 v2 v4 v7 v8
  · exact clause151 P h v0 v1 hp v2 v5 v6 v7

private theorem clause153 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause49 P h hp v3 v2 v4 v6 v7
  · exact clause45 P h v0 hp v1 v2 v5 v6

private theorem clause154 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause40 P h v0 hp v1 v2 v5 v6
  · exact clause55 P h hp v3 v2 v4 v6 v7

private theorem clause155 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause154 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause153 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause156 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause155 P h v0 v1 hp v2 v5 v6 v7
  · exact clause70 P h hp v3 v2 v4 v7 v8

private theorem clause157 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause152 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause156 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause158 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause157 P h v0 v1 hp v2 v6 v7 v8 v9
  · exact clause77 P h hp v3 v2 v4 v9 v5

private theorem clause159 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause55 P h v0 hp v1 v2 v5 v6
  · exact clause73 P h hp v3 v2 v4 v6 v7

private theorem clause160 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause66 P h hp v3 v2 v4 v6 v7
  · exact clause58 P h v0 hp v1 v2 v5 v6

private theorem clause161 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause160 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause159 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause162 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause40 P h v0 hp v1 v2 v5 v6
  · exact clause161 P h hp v2 v3 v4 v6 v7 v8

private theorem clause163 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause66 P h hp v3 v2 v4 v6 v7
  · exact clause52 P h v0 hp v1 v2 v5 v6

private theorem clause164 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause49 P h v0 hp v1 v2 v5 v6
  · exact clause73 P h hp v3 v2 v4 v6 v7

private theorem clause165 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause163 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause164 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause166 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause165 P h hp v2 v3 v4 v6 v7 v8
  · exact clause45 P h v0 hp v1 v2 v5 v6

private theorem clause167 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause162 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause166 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause168 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause75 P h hp v3 v2 v4 v9 v5
  · exact clause167 P h v0 v1 hp v2 v6 v7 v8 v9

private theorem clause169 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause158 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause168 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause170 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause131 P h v0 v1 hp v5 v6
  · exact clause169 P h v1 hp v2 v3 v4 v6 v7 v8 v9

private theorem clause171 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause134 P h v0 hp
  · exact clause125 P h v1 v2 hp v3

private theorem clause172 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause171 P h hp v0 v1 v2
  · exact clause121 P h hp v0 v1 v2

private theorem clause173 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v2 v3 hp v4 v7 v5
  · exact clause73 P h v0 v2 v1 hp v6 v7

private theorem clause174 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause70 P h v0 v2 v1 hp v6 v7
  · exact clause75 P h v2 v3 hp v4 v7 v5

private theorem clause175 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause174 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause173 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause176 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause49 P h v0 hp v1 v2 v6 v7
  · exact clause175 P h hp v2 v3 v4 v5 v7 v8

private theorem clause177 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause62 P h v0 v2 v1 hp v6 v7
  · exact clause75 P h v2 v3 hp v4 v7 v5

private theorem clause178 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v2 v3 hp v4 v7 v5
  · exact clause66 P h v0 v2 v1 hp v6 v7

private theorem clause179 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause177 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause178 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause180 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause179 P h hp v2 v3 v4 v5 v7 v8
  · exact clause52 P h v0 hp v1 v2 v6 v7

private theorem clause181 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause180 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause176 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause182 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause181 P h hp v2 v3 v4 v5 v7 v8 v9
  · exact clause35 P h v0 hp v1 v2 v6 v7

private theorem clause183 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause66 P h hp v3 v2 v4 v6 v7
  · exact clause58 P h v0 hp v1 v2 v5 v6

private theorem clause184 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause183 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause159 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause185 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v2 v3 hp v4 v8 v5
  · exact clause184 P h v0 v1 v2 hp v6 v7 v8

private theorem clause186 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause177 P h hp v2 v3 v4 v5 v6 v8 v9
  · exact clause58 P h v0 hp v1 v2 v7 v8

private theorem clause187 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause186 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause185 P h v0 v1 hp v3 v4 v5 v6 v7 v8

private theorem clause198 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause30 P h hp v3 v2 v4 v6 v7
  · exact clause28 P h v0 hp v1 v2 v5 v6

private theorem clause199 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h v0 hp v1 v2 v5 v6
  · exact clause40 P h hp v3 v2 v4 v6 v7

private theorem clause200 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause198 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause199 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause201 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause14 P h hp v1 v0 v2 v3 v4
  · exact clause8 P h hp v0 v3

private theorem clause202 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause134 P h hp v2
  · exact clause201 P h hp v0 v1 v2 v3

private theorem clause203 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause86 P h v0 hp v3
  · exact clause90 P h v0 v2 hp v1 v3 v4

private theorem clause204 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause203 P h hp v0 v1 v3 v4
  · exact clause141 P h hp v2

private theorem clause205 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause204 P h v0 v1 v2 hp v3
  · exact clause96 P h v2 hp

private theorem clause206 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause202 P h v0 v2 hp v3
  · exact clause205 P h v1 v2 hp v4

private theorem clause207 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause2 P h v0 hp v1
  · exact clause206 P h v0 hp v1 v2 v3

private theorem clause208 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause55 P h v0 hp v1 v2 v5 v6
  · exact clause70 P h hp v3 v2 v4 v6 v7

private theorem clause209 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause208 P h v0 v1 v2 v3 hp v7 v8 v9
  · exact clause75 P h v3 v4 hp v5 v9 v6

private theorem clause210 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause187 P h v0 v1 hp v3 v4 v5 v6 v7 v8
  · exact clause209 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause211 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause210 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause185 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause212 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 8 = -1) (v10 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause200 P h v0 v1 hp v2 v6 v7 v8
  · exact clause211 P h hp v2 v3 v4 v5 v8 v9 v10

private theorem clause213 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h v0 hp v1 v2 v5 v6
  · exact clause45 P h hp v3 v2 v4 v6 v7

private theorem clause214 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 8 = -1) (v11 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause212 P h v0 v1 hp v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause182 P h v2 v3 hp v4 v5 v6 v8 v9 v10 v11

private theorem clause215 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 8 = -1) (v10 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause214 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause28 P h v0 hp v1 v2 v6 v7

private theorem clause242 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause55 P h v0 hp v1 v2 v5 v6
  · exact clause70 P h hp v3 v2 v4 v6 v7

private theorem clause243 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause242 P h v0 v1 v2 v3 hp v7 v8 v9
  · exact clause75 P h v3 v4 hp v5 v9 v6

private theorem clause244 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause187 P h v0 v1 hp v3 v4 v5 v6 v7 v8
  · exact clause243 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause245 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause244 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause185 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause249 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause38 P h v0 hp v1 v2 v6 v7
  · exact clause245 P h hp v2 v3 v4 v5 v7 v8 v9

private theorem clause255 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause207 P h v0 v1 hp v2
  · exact clause148 P h v1 hp v2

private theorem clause258 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause57 P h v0 hp v1 v2 v5 v6
  · exact clause70 P h hp v3 v2 v4 v6 v7

private theorem clause259 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause62 P h hp v3 v2 v4 v6 v7
  · exact clause60 P h v0 hp v1 v2 v5 v6

private theorem clause260 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause259 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause258 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause261 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause260 P h v0 v1 v2 hp v6 v7 v8
  · exact clause75 P h v2 v3 hp v4 v8 v5

private theorem clause262 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause261 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause10 P h v3 v4 hp

private theorem clause263 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause66 P h hp v3 v2 v4 v6 v7
  · exact clause60 P h v0 hp v1 v2 v5 v6

private theorem clause264 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause57 P h v0 hp v1 v2 v5 v6
  · exact clause73 P h hp v3 v2 v4 v6 v7

private theorem clause265 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause263 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause264 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause266 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v2 v3 hp v4 v8 v5
  · exact clause265 P h v0 v1 v2 hp v6 v7 v8

private theorem clause267 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause262 P h v0 v1 hp v2 v3 v5 v6 v7
  · exact clause266 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause268 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause267 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause10 P h v2 v3 hp

private theorem clause269 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause113 P h hp v5
  · exact clause76 P h v0 v2 v1 v3 v4 hp

private theorem clause270 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause269 P h v0 v1 v2 v4 v5 hp
  · exact clause88 P h v4 v3 hp

private theorem clause271 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 1 2 = false) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause270 P h v2 hp v3 v4 v5 v7
  · exact clause73 P h v0 v2 v1 hp v6 v7

private theorem clause272 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause271 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause5 P h v3 hp v4

private theorem clause273 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause113 P h hp v5
  · exact clause74 P h v0 v2 v1 v3 v4 hp

private theorem clause274 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause70 P h v0 v2 v1 hp v5 v6
  · exact clause273 P h v2 hp v3 v4 v6 v7

private theorem clause275 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 1 2 = false) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause274 P h v0 v1 v2 v3 v5 v6 v7 hp
  · exact clause88 P h v5 v4 hp

private theorem clause276 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause275 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause272 P h v0 v1 hp v2 v4 v5 v6

private theorem clause277 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause276 P h v0 v1 v2 hp v3 v4 v5
  · exact clause5 P h v2 hp v3

private theorem clause278 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause277 P h v2 v3 v4 hp v6 v7
  · exact clause268 P h v0 v1 v4 hp v5 v6 v7

private theorem clause279 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause57 P h v0 hp v1 v2 v4 v5
  · exact clause278 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause280 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause113 P h hp v5
  · exact clause74 P h v0 v2 v1 v3 v4 hp

private theorem clause281 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause280 P h v0 v1 v2 v4 v5 hp
  · exact clause88 P h v4 v3 hp

private theorem clause282 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 1 2 = false) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause62 P h v0 v2 v1 hp v6 v7
  · exact clause281 P h v2 hp v3 v4 v5 v7

private theorem clause283 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause282 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause5 P h v3 hp v4

private theorem clause284 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v7 v5
  · exact clause66 P h v0 v2 v1 hp v6 v7

private theorem clause285 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause113 P h hp v7
  · exact clause284 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause286 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause283 P h v0 v1 hp v2 v3 v4 v5
  · exact clause285 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause287 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause286 P h v0 v1 v2 v4 v5 v6 hp
  · exact clause88 P h v4 v3 hp

private theorem clause288 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 1 2 = false) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause287 P h hp v2 v3 v4 v5 v7 v8
  · exact clause60 P h v0 hp v1 v2 v6 v7

private theorem clause289 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause288 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause5 P h v3 hp v4

private theorem clause290 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause289 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause279 P h v0 v1 hp v2 v4 v5 v6

private theorem clause291 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause290 P h v0 v1 v2 hp v3 v4 v5
  · exact clause268 P h v0 v1 v2 hp v3 v4 v5

private theorem clause292 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 1 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v2 hp
  · exact clause88 P h v1 v0 hp

private theorem clause293 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.lt 10 0 2 = false) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause292 P h v1 v2 hp
  · exact clause9 P h v0 v2 hp

private theorem clause294 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 1 2 = false) : False := by
  cases hp : P.lt 10 0 2
  · exact clause293 P h v0 v1 hp
  · exact clause6 P h v0 v1 hp

private theorem clause295 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.sgn 1 3 = 1) (v2 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause294 P h v0 hp
  · exact clause84 P h v0 hp v1 v2

private theorem clause296 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause85 P h v0 v1 hp
  · exact clause295 P h v0 v1 hp

private theorem clause297 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause296 P h v0 hp
  · exact clause83 P h hp

private theorem clause298 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause88 P h v1 hp v2
  · exact clause5 P h v0 hp v1

private theorem clause299 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause298 P h hp v0 v1

private theorem clause304 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 3 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause112 P h hp v2 v3 v0
  · exact clause82 P h v0 v1 v2 hp

private theorem clause305 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause304 P h hp v1 v2 v4
  · exact clause109 P h v2 v4 hp v3 v0

private theorem clause306 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause305 P h v0 v1 v2 v3 hp
  · exact clause107 P h v2 hp v3 v0

private theorem clause307 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause93 P h v1 v3 v0 v2 hp v6
  · exact clause306 P h v1 v4 v5 hp

private theorem clause308 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause307 P h hp v1 v2 v3 v4 v5 v6
  · exact clause4 P h v0 hp v1

private theorem clause309 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause308 P h v0 v1 hp v2 v3 v4 v5
  · exact clause89 P h v2 hp v5

private theorem clause310 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause309 P h v0 hp v2 v3 v4 v5
  · exact clause79 P h v0 v1 hp v2 v4 v3

private theorem clause311 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v4
  · exact clause310 P h v0 v1 hp v2 v3 v4

private theorem clause312 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v2 hp
  · exact clause311 P h v0 v1 v2 v3 hp

private theorem clause313 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause312 P h v0 hp v1 v2

private theorem clause314 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause27 P h v0 v2 v1 v3 v6 hp
  · exact clause45 P h v2 v4 v3 v5 hp v7

private theorem clause315 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause43 P h v2 v4 v3 v5 hp v7
  · exact clause26 P h v0 v2 v1 v3 v6 hp

private theorem clause316 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause315 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause314 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause317 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause16 P h hp v1 v0 v2 v3 v4
  · exact clause8 P h hp v0 v3

private theorem clause318 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause134 P h hp v2
  · exact clause317 P h hp v0 v1 v2 v3

private theorem clause319 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause318 P h v0 v1 hp v3
  · exact clause80 P h v2 hp v3

private theorem clause320 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause319 P h v0 v1 hp v2
  · exact clause104 P h v2 v4 hp v3 v1

private theorem clause321 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause320 P h v0 v1 v2 v3 hp
  · exact clause102 P h v2 hp v3 v1

private theorem clause322 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause321 P h v0 v1 hp v6
  · exact clause316 P h v0 v1 v2 v3 v4 hp v5

private theorem clause323 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause43 P h v2 v4 v3 v5 hp v7
  · exact clause28 P h v0 v2 v1 v3 v6 hp

private theorem clause324 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause29 P h v0 v2 v1 v3 v6 hp
  · exact clause45 P h v2 v4 v3 v5 hp v7

private theorem clause325 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause323 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause324 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause326 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause325 P h v0 v1 v2 v3 v4 hp v5
  · exact clause148 P h v1 hp v6

private theorem clause327 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause322 P h v0 hp v1 v2 v3 v4 v5
  · exact clause326 P h v0 hp v1 v2 v3 v4 v5

private theorem clause328 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause16 P h hp v1 v0 v2 v3 v4
  · exact clause8 P h hp v0 v3

private theorem clause329 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause134 P h hp v2
  · exact clause328 P h hp v0 v1 v2 v3

private theorem clause330 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause329 P h v0 v1 hp v3
  · exact clause80 P h v2 hp v3

private theorem clause331 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause330 P h v0 v1 hp v2
  · exact clause104 P h v2 v4 hp v3 v1

private theorem clause332 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause331 P h v0 v1 v2 v3 hp
  · exact clause102 P h v2 hp v3 v1

private theorem clause333 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause35 P h v2 v3 hp v4 v6 v7
  · exact clause213 P h v0 v1 hp v3 v4 v5 v6 v7

private theorem clause334 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause24 P h v0 v2 v1 hp v5 v6
  · exact clause37 P h v2 v3 hp v4 v6 v7

private theorem clause335 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause334 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause333 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause336 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause335 P h v0 v1 hp v2 v3 v4 v5
  · exact clause327 P h v0 hp v2 v3 v5 v6

private theorem clause337 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause332 P h v0 hp v3 v5
  · exact clause336 P h v0 hp v1 v2 v3 v4 v5

private theorem clause338 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause22 P h v0 v2 v1 hp v5 v6
  · exact clause37 P h v2 v3 hp v4 v6 v7

private theorem clause339 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause35 P h v2 v3 hp v4 v6 v7
  · exact clause23 P h v0 v2 v1 hp v5 v6

private theorem clause340 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause338 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause339 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause341 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause340 P h v0 hp v1 v2 v3 v4 v5
  · exact clause148 P h hp v4 v6

private theorem clause342 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause337 P h v0 v2 v3 hp v4 v5
  · exact clause341 P h v0 v1 v2 v3 hp v4 v5

private theorem clause343 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause342 P h v0 hp v1 v2 v3 v4
  · exact clause327 P h v0 hp v1 v2 v3 v4

private theorem clause344 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause35 P h v2 v3 hp v4 v6 v7
  · exact clause23 P h v0 v2 v1 hp v5 v6

private theorem clause345 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause338 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause344 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause346 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause345 P h v0 v1 hp v2 v3 v4 v5
  · exact clause316 P h v0 v1 hp v2 v3 v4 v5

private theorem clause347 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause16 P h hp v1 v0 v2 v3 v4
  · exact clause8 P h hp v0 v3

private theorem clause348 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause347 P h v0 v1 v2 hp v3
  · exact clause141 P h v0 hp

private theorem clause349 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause105 P h v2 hp v0 v3
  · exact clause103 P h v2 hp v3 v1

private theorem clause350 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause3 P h v0 hp v1
  · exact clause349 P h v1 hp v2 v3

private theorem clause351 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause80 P h hp v1 v2
  · exact clause350 P h v0 hp v2 v3

private theorem clause352 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause134 P h v0 hp
  · exact clause351 P h v1 hp v2 v3

private theorem clause353 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause352 P h hp v1 v2 v3
  · exact clause348 P h hp v0 v1 v2

private theorem clause354 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause353 P h v0 v1 hp v5
  · exact clause346 P h v0 v1 v2 v3 hp v4

private theorem clause355 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause354 P h v0 v1 v2 v3 v4 hp
  · exact clause343 P h v0 v2 v3 v4 hp

private theorem clause356 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause333 P h v0 v1 hp v3 v4 v5 v6 v7
  · exact clause28 P h v0 hp v1 v2 v5 v6

private theorem clause357 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause356 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause213 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause358 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause355 P h v0 hp v1 v2 v5
  · exact clause357 P h v0 hp v1 v2 v3 v4 v5

private theorem clause359 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause24 P h v0 hp v1 v2 v5 v6
  · exact clause323 P h v0 v1 hp v2 v3 v4 v5 v7

private theorem clause360 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause359 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause358 P h v0 v3 v4 v5 hp v6

private theorem clause361 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause355 P h v0 hp v2 v3 v5
  · exact clause360 P h v0 hp v1 v2 v3 v4 v5

private theorem clause362 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause37 P h hp v3 v2 v4 v6 v7
  · exact clause29 P h v0 hp v1 v2 v5 v6

private theorem clause363 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause361 P h v0 hp v2 v3 v4 v6
  · exact clause362 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause364 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause363 P h v0 v1 v2 v3 v4 hp v5
  · exact clause358 P h v0 v2 v3 v4 hp v5

private theorem clause365 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause355 P h v0 hp v1 v2 v4
  · exact clause364 P h v0 hp v1 v2 v3 v4

private theorem clause366 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause17 P h hp v1 v0 v2 v3 v4
  · exact clause8 P h hp v0 v3

private theorem clause367 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause134 P h hp v2
  · exact clause366 P h hp v0 v1 v2 v3

private theorem clause368 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause367 P h v1 v2 hp v4
  · exact clause81 P h v3 hp v4 v0

private theorem clause369 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause368 P h hp v0 v1 v2 v3
  · exact clause106 P h hp v3 v4 v2

private theorem clause370 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause99 P h v2 v4 hp v3 v1
  · exact clause369 P h v0 v1 hp v2 v4

private theorem clause371 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause101 P h v2 hp v3 v1
  · exact clause370 P h v0 v1 v2 v3 hp

private theorem clause372 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause365 P h v0 v2 v3 hp v4
  · exact clause371 P h v0 v1 hp v5

private theorem clause373 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause355 P h v0 hp v1 v2 v3
  · exact clause372 P h v0 hp v1 v2 v3 v4

private theorem clause374 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause373 P h v0 v1 v2 v3 hp
  · exact clause343 P h v0 v1 v2 v3 hp

private theorem clause375 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause1 P h v0 hp v1
  · exact clause87 P h v1 hp v2

private theorem clause376 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause375 P h hp v0 v2
  · exact clause8 P h hp v0 v1

private theorem clause377 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause134 P h hp v0
  · exact clause376 P h hp v0 v1

private theorem clause378 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause377 P h hp v3
  · exact clause81 P h v1 hp v2 v0

private theorem clause379 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause378 P h v0 v1 v3 hp
  · exact clause94 P h v2 hp v4

private theorem clause380 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause379 P h hp v0 v1 v2 v3
  · exact clause106 P h hp v2 v4 v0

private theorem clause381 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause380 P h v1 hp v2 v3 v4
  · exact clause100 P h v2 v4 v1 v3 v0 hp

private theorem clause382 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause99 P h v1 v3 hp v2 v0
  · exact clause381 P h v0 hp v1 v2 v3

private theorem clause383 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause101 P h v1 hp v2 v0
  · exact clause382 P h v0 v1 v2 hp

private theorem clause384 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause86 P h v1 hp v2
  · exact clause0 P h v0 hp v1

private theorem clause385 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause12 P h hp v1 v0 v2 v3 v4
  · exact clause384 P h hp v0 v5

private theorem clause386 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause385 P h hp v0 v1 v2 v3 v4
  · exact clause141 P h hp v2

private theorem clause387 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause386 P h v0 v1 v2 v3 hp
  · exact clause96 P h v2 hp

private theorem clause388 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause202 P h v0 v1 hp v2
  · exact clause387 P h v0 v1 hp v2

private theorem clause389 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause388 P h v0 v1 hp
  · exact clause383 P h v1 hp v2

private theorem clause390 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause389 P h v0 v1 hp
  · exact clause255 P h v0 v1 hp

private theorem clause391 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause105 P h v2 hp v0 v3
  · exact clause103 P h v2 hp v3 v1

private theorem clause397 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause21 P h v0 v2 v1 v3 hp v4
  · exact clause172 P h v0 v1 hp

private theorem clause398 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause397 P h v0 hp v1 v2 v3
  · exact clause390 P h v0 hp

private theorem clause399 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause398 P h hp v0 v1 v4
  · exact clause374 P h hp v2 v3 v5

private theorem clause400 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause37 P h hp v1 v0 v2 v3 v4
  · exact clause399 P h hp v0 v1 v2 v3 v4

private theorem clause401 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause19 P h v0 v2 v1 v3 hp v4
  · exact clause172 P h v0 v1 hp

private theorem clause402 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause401 P h v0 v1 hp v2 v5
  · exact clause45 P h hp v3 v2 v4 v5 v6

private theorem clause403 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause402 P h v0 hp v1 v2 v3 v4 v5
  · exact clause390 P h v0 hp

private theorem clause404 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause400 P h v1 v2 v3 hp v4
  · exact clause403 P h v0 v1 v2 v3 hp v4

private theorem clause405 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause404 P h hp v0 v1 v2 v3
  · exact clause374 P h hp v1 v2 v3

private theorem clause406 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause20 P h v0 v2 v1 v3 hp v4
  · exact clause172 P h v0 v1 hp

private theorem clause407 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v3 v2 v4 v5 v6
  · exact clause406 P h v0 v1 hp v2 v5

private theorem clause408 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause407 P h v0 hp v1 v2 v3 v4 v5
  · exact clause390 P h v0 hp

private theorem clause409 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause408 P h v0 hp v1 v2 v3 v4
  · exact clause405 P h hp v1 v2 v4

private theorem clause410 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause409 P h hp v0 v1 v2 v3
  · exact clause374 P h hp v0 v1 v3

private theorem clause411 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause18 P h v0 v2 v1 v3 hp v4
  · exact clause172 P h v0 v1 hp

private theorem clause412 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause411 P h v0 v1 hp v2 v5
  · exact clause43 P h hp v3 v2 v4 v5 v6

private theorem clause413 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause412 P h v0 hp v1 v2 v3 v4 v5
  · exact clause390 P h v0 hp

private theorem clause414 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause413 P h v0 v1 v2 v3 hp v4
  · exact clause410 P h v2 v3 hp v4

private theorem clause415 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause414 P h v0 hp v1 v2 v3
  · exact clause405 P h hp v1 v2 v3

private theorem clause416 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause415 P h hp v0 v1 v2
  · exact clause374 P h hp v0 v1 v2

private theorem clause417 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause56 P h v0 v2 v1 v3 hp v4
  · exact clause416 P h v0 v1 hp

private theorem clause418 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause18 P h v0 hp v1 v2 v5 v6
  · exact clause39 P h hp v3 v2 v4 v6 v7

private theorem clause419 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause31 P h hp v3 v2 v4 v6 v7
  · exact clause20 P h v0 hp v1 v2 v5 v6

private theorem clause420 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause418 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause419 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause421 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause19 P h v0 hp v1 v2 v5 v6
  · exact clause41 P h hp v3 v2 v4 v6 v7

private theorem clause422 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause420 P h v0 v1 hp v2 v3 v4 v6
  · exact clause421 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause423 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause33 P h hp v3 v2 v4 v6 v7
  · exact clause21 P h v0 hp v1 v2 v5 v6

private theorem clause424 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause423 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause422 P h v0 v1 v3 v4 v5 hp v6

private theorem clause425 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause420 P h v0 v1 hp v2 v3 v4 v5
  · exact clause424 P h v0 v1 hp v2 v3 v4 v5

private theorem clause426 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause425 P h v0 hp v1 v2 v3 v4
  · exact clause390 P h v0 hp

private theorem clause427 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause3 P h v0 hp v1
  · exact clause391 P h v1 hp v2 v3

private theorem clause428 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause80 P h hp v1 v2
  · exact clause427 P h v0 hp v2 v3

private theorem clause429 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause134 P h v0 hp
  · exact clause428 P h v1 hp v2 v3

private theorem clause430 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause429 P h hp v1 v2 v3
  · exact clause348 P h hp v0 v1 v2

private theorem clause431 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause430 P h v0 v1 v2 hp
  · exact clause332 P h v0 v1 v2 hp

private theorem clause432 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause431 P h v0 hp v3
  · exact clause29 P h v0 v1 hp v2 v3 v4

private theorem clause433 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause426 P h hp v2 v3 v4 v6
  · exact clause432 P h hp v0 v1 v4 v5

private theorem clause434 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause33 P h hp v1 v0 v2 v4 v5
  · exact clause433 P h hp v0 v1 v2 v3 v4 v5

private theorem clause435 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h v0 hp v1 v2 v5 v6
  · exact clause41 P h hp v3 v2 v4 v6 v7

private theorem clause436 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause431 P h v0 hp v4
  · exact clause435 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause437 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause434 P h v1 v2 v3 v4 hp v5
  · exact clause436 P h v0 v1 v2 v3 v4 hp v5

private theorem clause438 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause426 P h hp v1 v2 v3 v4
  · exact clause437 P h hp v0 v1 v2 v3 v4

private theorem clause439 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause31 P h hp v3 v2 v4 v6 v7
  · exact clause28 P h v0 hp v1 v2 v5 v6

private theorem clause440 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause431 P h v0 hp v4
  · exact clause439 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause441 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause440 P h v0 hp v1 v2 v3 v4 v5
  · exact clause438 P h hp v1 v2 v3 v5

private theorem clause442 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause426 P h hp v0 v1 v2 v4
  · exact clause441 P h hp v0 v1 v2 v3 v4

private theorem clause443 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause24 P h v0 hp v1 v2 v5 v6
  · exact clause39 P h hp v3 v2 v4 v6 v7

private theorem clause444 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause431 P h v0 hp v4
  · exact clause443 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause445 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause444 P h v0 v1 v2 v3 v4 hp v5
  · exact clause442 P h v2 v3 v4 hp v5

private theorem clause446 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause445 P h v0 hp v1 v2 v3 v4
  · exact clause438 P h hp v1 v2 v3 v4

private theorem clause447 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause426 P h hp v0 v1 v2 v3
  · exact clause446 P h hp v0 v1 v2 v3

private theorem clause448 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause383 P h v0 v1 hp
  · exact clause148 P h v0 v1 hp

private theorem clause449 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v3
  · exact clause22 P h hp v1 v0 v2 v3 v4

private theorem clause450 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause449 P h hp v0 v1 v2 v3
  · exact clause448 P h hp v2

private theorem clause451 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause447 P h v2 v3 hp v5
  · exact clause450 P h v0 v1 hp v4

private theorem clause452 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause451 P h hp v0 v1 v2 v3 v4
  · exact clause39 P h hp v1 v0 v2 v3 v4

private theorem clause453 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause31 P h hp v2 v1 v3 v5 v6
  · exact clause131 P h v0 hp v1 v4 v5

private theorem clause454 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause453 P h hp v0 v1 v2 v3 v4 v5
  · exact clause448 P h hp v3

private theorem clause455 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause452 P h v0 v1 v2 hp v4
  · exact clause454 P h v0 v1 v2 v3 hp v4

private theorem clause456 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause447 P h v1 v2 hp v3
  · exact clause455 P h v0 v1 v2 hp v3

private theorem clause457 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v3
  · exact clause23 P h hp v1 v0 v2 v3 v4

private theorem clause458 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause457 P h v0 hp v1 v4 v5
  · exact clause41 P h hp v2 v1 v3 v5 v6

private theorem clause459 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause458 P h hp v0 v1 v2 v3 v4 v5
  · exact clause448 P h hp v3

private theorem clause460 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause456 P h hp v0 v1 v4
  · exact clause459 P h hp v0 v1 v2 v3 v4

private theorem clause461 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause442 P h v0 v1 hp v2 v3
  · exact clause460 P h v0 v1 hp v2 v3

private theorem clause462 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v3
  · exact clause27 P h hp v1 v0 v2 v3 v4

private theorem clause463 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause33 P h hp v2 v1 v3 v5 v6
  · exact clause462 P h v0 hp v1 v4 v5

private theorem clause464 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause463 P h hp v0 v1 v2 v3 v4 v5
  · exact clause448 P h hp v3

private theorem clause465 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause464 P h v0 v1 v2 v3 hp v4
  · exact clause461 P h v1 v2 hp v4

private theorem clause466 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause456 P h hp v0 v1 v3
  · exact clause465 P h hp v0 v1 v2 v3

private theorem clause467 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause447 P h v0 v1 hp v2
  · exact clause466 P h v0 v1 hp v2

private theorem clause468 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause467 P h v0 v1 hp
  · exact clause48 P h v0 v2 v1 v3 hp v4

private theorem clause469 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause468 P h hp v0 v1 v2 v3
  · exact clause417 P h hp v0 v1 v2 v3

private theorem clause470 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause46 P h v2 v4 v3 v5 hp v7
  · exact clause32 P h v0 v2 v1 v3 v6 hp

private theorem clause471 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause470 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause469 P h hp v3 v4 v6

private theorem clause472 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause36 P h v0 v2 v1 v3 v6 hp
  · exact clause54 P h v2 v4 v3 v5 hp v7

private theorem clause473 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause471 P h v0 v1 hp v3 v4 v5 v6
  · exact clause472 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause474 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause473 P h hp v2 v3 v4 v5 v7 v8
  · exact clause27 P h v0 hp v1 v2 v6 v7

private theorem clause475 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v5
  · exact clause474 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause476 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause475 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause469 P h hp v2 v3 v6

private theorem clause477 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause476 P h hp v0 v1 v2 v3 v4 v5
  · exact clause448 P h hp v3

private theorem clause478 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause44 P h v0 v2 v1 v3 v6 hp
  · exact clause54 P h v2 v4 v3 v5 hp v7

private theorem clause479 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause478 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause417 P h v2 hp v3 v4 v6

private theorem clause480 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause46 P h v2 v4 v3 v5 hp v7
  · exact clause40 P h v0 v2 v1 v3 v6 hp

private theorem clause481 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause480 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause479 P h v0 v1 hp v3 v4 v5 v6

private theorem clause482 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause23 P h v0 hp v1 v2 v6 v7
  · exact clause481 P h hp v2 v3 v4 v5 v7 v8

private theorem clause483 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v5
  · exact clause482 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause484 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause477 P h v1 v3 v4 v5 hp v6
  · exact clause483 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause485 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause484 P h v0 v1 hp v2 v3 v4 v5
  · exact clause469 P h hp v2 v3 v5

private theorem clause486 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause485 P h hp v0 v1 v2 v3 v4
  · exact clause448 P h hp v3

private theorem clause487 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause46 P h v2 v4 v3 v5 hp v7
  · exact clause30 P h v0 v2 v1 v3 v6 hp

private theorem clause488 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause487 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause469 P h hp v3 v4 v6

private theorem clause489 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause34 P h v0 v2 v1 v3 v6 hp
  · exact clause54 P h v2 v4 v3 v5 hp v7

private theorem clause490 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause488 P h v0 v1 hp v3 v4 v5 v6
  · exact clause489 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause491 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause490 P h hp v1 v2 v3 v4 v6 v7
  · exact clause131 P h v0 hp v1 v5 v6

private theorem clause492 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause491 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause486 P h hp v2 v3 v4 v6

private theorem clause493 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause492 P h v0 hp v1 v2 v3 v4 v5
  · exact clause469 P h hp v1 v2 v5

private theorem clause494 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause493 P h hp v0 v1 v2 v3 v4
  · exact clause448 P h hp v2

private theorem clause495 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause42 P h v0 v2 v1 v3 v6 hp
  · exact clause54 P h v2 v4 v3 v5 hp v7

private theorem clause496 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause495 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause417 P h v2 hp v3 v4 v6

private theorem clause497 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause46 P h v2 v4 v3 v5 hp v7
  · exact clause38 P h v0 v2 v1 v3 v6 hp

private theorem clause498 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause497 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause496 P h v0 v1 hp v3 v4 v5 v6

private theorem clause499 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause22 P h v0 hp v1 v2 v6 v7
  · exact clause498 P h hp v2 v3 v4 v5 v7 v8

private theorem clause500 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v5
  · exact clause499 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause501 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause500 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause494 P h v3 v4 v5 hp v6

private theorem clause502 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause501 P h v0 hp v1 v2 v3 v4 v5
  · exact clause486 P h hp v2 v3 v4 v5

private theorem clause503 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause502 P h v0 hp v1 v2 v3 v4
  · exact clause469 P h hp v1 v2 v4

private theorem clause504 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause503 P h hp v0 v1 v2 v3
  · exact clause448 P h hp v2

private theorem clause505 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause46 P h v2 v4 v3 v5 hp v7
  · exact clause38 P h v0 v2 v1 v3 v6 hp

private theorem clause506 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause505 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause496 P h v0 v1 hp v3 v4 v5 v6

private theorem clause507 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause506 P h v0 v1 hp v2 v3 v4 v5
  · exact clause469 P h hp v2 v3 v5

private theorem clause508 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause20 P h hp v1 v0 v2 v3 v4
  · exact clause431 P h hp v0 v3

private theorem clause509 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause28 P h hp v1 v0 v2 v3 v4

private theorem clause510 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause508 P h hp v0 v1 v2 v3
  · exact clause509 P h hp v0 v1 v2 v3

private theorem clause511 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause507 P h v0 v1 v2 v3 hp v5
  · exact clause510 P h v0 v1 v4 hp

private theorem clause512 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause511 P h v0 v1 v2 v3 hp v4
  · exact clause504 P h v2 v3 hp v4

private theorem clause513 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause46 P h v2 v4 v3 v5 hp v7
  · exact clause40 P h v0 v2 v1 v3 v6 hp

private theorem clause514 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause513 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause479 P h v0 v1 hp v3 v4 v5 v6

private theorem clause515 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause512 P h v0 hp v2 v3 v5
  · exact clause514 P h v0 hp v1 v2 v3 v4 v5

private theorem clause516 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause515 P h v0 hp v1 v2 v3 v4
  · exact clause469 P h hp v1 v2 v4

private theorem clause517 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause431 P h v0 hp v3
  · exact clause29 P h v0 v1 hp v2 v3 v4

private theorem clause518 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause21 P h v0 v1 hp v2 v3 v4
  · exact clause390 P h v0 hp

private theorem clause519 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause518 P h hp v0 v1 v2 v3
  · exact clause517 P h hp v0 v1 v2 v3

private theorem clause520 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause519 P h v0 v1 v4 hp
  · exact clause516 P h v0 v2 v3 hp v5

private theorem clause521 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause512 P h v0 hp v1 v2 v4
  · exact clause520 P h v0 hp v1 v2 v3 v4

private theorem clause522 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause521 P h v0 v1 v2 hp v3
  · exact clause504 P h v1 v2 hp v3

private theorem clause523 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause36 P h v0 v2 v1 v3 v6 hp
  · exact clause54 P h v2 v4 v3 v5 hp v7

private theorem clause524 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause471 P h v0 v1 hp v3 v4 v5 v6
  · exact clause523 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause525 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 0 1 = false) (v6 : P.lt 8 0 2 = false) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause524 P h v2 v3 v4 v5 v6 hp v8
  · exact clause19 P h v0 v2 v1 v3 v7 hp

private theorem clause526 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause525 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause431 P h hp v0 v6

private theorem clause527 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause526 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause522 P h hp v3 v4 v6

private theorem clause528 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause527 P h v0 v1 v2 v3 v4 hp v5
  · exact clause486 P h v1 v3 v4 hp v5

private theorem clause529 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause528 P h v0 v1 hp v2 v3 v4
  · exact clause469 P h hp v2 v3 v4

private theorem clause530 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause34 P h v0 v2 v1 v3 v6 hp
  · exact clause54 P h v2 v4 v3 v5 hp v7

private theorem clause531 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause488 P h v0 v1 hp v3 v4 v5 v6
  · exact clause530 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause532 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 0 1 = false) (v6 : P.lt 8 0 2 = false) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause18 P h v0 v2 v1 v3 v7 hp
  · exact clause531 P h v2 v3 v4 v5 v6 hp v8

private theorem clause533 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause532 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause431 P h hp v0 v6

private theorem clause534 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause533 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause529 P h v0 hp v3 v4 v6

private theorem clause535 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause534 P h v0 hp v1 v2 v3 v4 v5
  · exact clause522 P h hp v2 v3 v5

private theorem clause536 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause535 P h v0 v1 v2 v3 hp v4
  · exact clause504 P h v2 v3 hp v4

private theorem clause537 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause536 P h v0 hp v1 v2 v3
  · exact clause469 P h hp v1 v2 v3

private theorem clause538 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause34 P h v0 v2 v1 v3 v6 hp
  · exact clause54 P h v2 v4 v3 v5 hp v7

private theorem clause539 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause488 P h v0 v1 hp v3 v4 v5 v6
  · exact clause538 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause540 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 0 1 = false) (v6 : P.lt 8 0 2 = false) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause24 P h v0 v2 v1 v3 v7 hp
  · exact clause539 P h v2 v3 v4 v5 v6 hp v8

private theorem clause541 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause540 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause542 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause537 P h hp v3 v4 v6
  · exact clause541 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause543 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause542 P h hp v0 v1 v2 v3 v4 v5
  · exact clause522 P h hp v2 v3 v5

private theorem clause544 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause543 P h v0 v1 v2 v3 hp v4
  · exact clause504 P h v2 v3 hp v4

private theorem clause545 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause544 P h v0 hp v1 v2 v3
  · exact clause469 P h hp v1 v2 v3

private theorem clause546 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause36 P h v0 v2 v1 v3 v6 hp
  · exact clause54 P h v2 v4 v3 v5 hp v7

private theorem clause547 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause471 P h v0 v1 hp v3 v4 v5 v6
  · exact clause546 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause548 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 0 1 = false) (v6 : P.lt 8 0 2 = false) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause547 P h v2 v3 v4 v5 v6 hp v8
  · exact clause25 P h v0 v2 v1 v3 v7 hp

private theorem clause549 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause548 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause550 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause545 P h hp v3 v4 v6
  · exact clause549 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause551 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause537 P h hp v2 v3 v5
  · exact clause550 P h hp v0 v1 v2 v3 v4 v5

private theorem clause552 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause551 P h hp v0 v1 v2 v3 v4
  · exact clause522 P h hp v1 v2 v4

private theorem clause553 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause552 P h v0 v1 v2 hp v3
  · exact clause504 P h v1 v2 hp v3

private theorem clause554 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause553 P h hp v0 v1 v2
  · exact clause469 P h hp v0 v1 v2

private theorem clause555 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause554 P h v0 v1 hp
  · exact clause66 P h v0 v2 v1 v3 hp v4

private theorem clause556 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause36 P h v0 v2 v1 v3 v6 hp
  · exact clause58 P h v2 v4 v3 v5 hp v7

private theorem clause557 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause60 P h v2 v4 v3 v5 hp v7
  · exact clause37 P h v0 v2 v1 v3 v6 hp

private theorem clause558 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause556 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause557 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause559 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause447 P h v0 v1 v4 hp
  · exact clause52 P h v0 v2 v1 v3 hp v5

private theorem clause560 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause50 P h v2 v4 v3 v5 hp v7
  · exact clause32 P h v0 v2 v1 v3 v6 hp

private theorem clause561 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause560 P h v0 v1 v2 hp v3 v4 v6 v7
  · exact clause559 P h v2 hp v3 v4 v5 v7

private theorem clause562 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause561 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause558 P h v0 v1 hp v2 v3 v5 v6

private theorem clause563 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause562 P h v2 v3 v4 v5 v6 hp v7
  · exact clause25 P h v0 v2 v1 v3 v6 hp

private theorem clause564 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause563 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause448 P h v1 hp

private theorem clause565 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause50 P h hp v3 v2 v4 v6 v7
  · exact clause34 P h v0 hp v1 v2 v5 v6

private theorem clause566 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause31 P h v0 hp v1 v2 v5 v6
  · exact clause60 P h hp v3 v2 v4 v6 v7

private theorem clause567 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause565 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause566 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause568 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.lt 10 0 1 = true) (v7 : P.lt 10 0 2 = true) (v8 : P.sgn 0 10 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 0 8 = -1) (v12 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause567 P h v2 v3 v4 v5 v10 hp v11
  · exact clause215 P h v0 v1 v3 v6 v7 v8 v9 v10 hp v11 v12

private theorem clause569 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.lt 10 0 1 = true) (v7 : P.lt 10 0 2 = true) (v8 : P.sgn 0 10 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 8 = -1) (v11 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause24 P h v0 v2 v1 v3 v9 hp
  · exact clause568 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11

private theorem clause570 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.lt 10 0 1 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 8 = -1) (v10 : P.sgn 0 9 = -1) (v11 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v11
  · exact clause569 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10

private theorem clause571 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) (v10 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause570 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause564 P h v0 v1 v2 hp v3 v4 v8

private theorem clause572 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v6 hp
  · exact clause571 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause573 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause572 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause448 P h v1 hp

private theorem clause574 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause573 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause575 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause60 P h v1 v3 v2 v4 hp v6
  · exact clause365 P h v0 v1 v2 v5 hp

private theorem clause576 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause559 P h hp v1 v2 v3 v4 v5
  · exact clause575 P h v0 hp v1 v2 v3 v4 v5

private theorem clause577 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause42 P h v2 v4 v3 v5 hp v7
  · exact clause28 P h v0 v2 v1 v3 v6 hp

private theorem clause578 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause577 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause448 P h v1 hp

private theorem clause579 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause29 P h v0 v2 v1 v3 v6 hp
  · exact clause44 P h v2 v4 v3 v5 hp v7

private theorem clause580 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause578 P h v0 v1 v2 hp v3 v4 v6
  · exact clause579 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause581 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 0 2 = false) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause580 P h v0 v1 v2 v3 v4 v7 hp
  · exact clause58 P h v3 v5 v4 v6 hp v8

private theorem clause582 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 0 2 = false) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause581 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause448 P h v1 hp

private theorem clause583 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause38 P h v2 v3 hp v4 v6 v7
  · exact clause29 P h v0 v2 v1 hp v5 v6

private theorem clause584 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause583 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause200 P h v0 v1 v3 v4 v5 hp v6

private theorem clause585 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 0 2 = false) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause50 P h v3 v5 v4 v6 hp v8
  · exact clause584 P h v0 v1 v2 v3 v4 v7 hp

private theorem clause586 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause585 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause582 P h v0 v1 v2 hp v3 v4 v5 v7

private theorem clause587 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause586 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause576 P h v0 hp v3 v4 v5 v6

private theorem clause588 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause574 P h v0 v1 hp v2 v3 v4 v6 v7
  · exact clause587 P h v0 v1 hp v2 v3 v5 v6

private theorem clause589 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause588 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause448 P h v1 hp

private theorem clause590 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause589 P h hp v0 v1 v2 v3 v4 v5

private theorem clause591 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 8 = -1) (v11 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause249 P h v2 hp v3 v4 v5 v6 v8 v9 v10 v11
  · exact clause21 P h v0 v2 v1 hp v7 v8

private theorem clause592 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 8 = -1) (v10 : P.sgn 0 9 = -1) (v11 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v11
  · exact clause591 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10

private theorem clause593 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) (v10 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause592 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause431 P h hp v0 v5

private theorem clause594 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v4 hp
  · exact clause593 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause595 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause594 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause596 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause18 P h v0 v2 v1 hp v5 v6
  · exact clause32 P h v2 v3 hp v4 v6 v7

private theorem clause597 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause596 P h v0 v1 hp v2 v3 v5 v6 v7
  · exact clause595 P h v1 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause598 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause597 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause431 P h hp v0 v4

private theorem clause599 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause30 P h v2 v3 hp v4 v6 v7
  · exact clause19 P h v0 v2 v1 hp v5 v6

private theorem clause600 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause599 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause431 P h hp v0 v4

private theorem clause601 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause20 P h v0 v2 v1 hp v5 v6
  · exact clause40 P h v2 v3 hp v4 v6 v7

private theorem clause602 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause600 P h v1 hp v2 v3 v4 v5 v6
  · exact clause601 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause603 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause598 P h v1 v2 v3 v4 v5 hp v6 v7 v8
  · exact clause602 P h v0 v1 v2 v3 v5 hp v6

private theorem clause604 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause603 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause431 P h hp v0 v4

private theorem clause605 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause604 P h hp v0 v1 v4 v5 v6 v7 v8
  · exact clause590 P h hp v2 v3 v4 v7 v8

private theorem clause606 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause50 P h v0 v2 v1 v3 hp v6
  · exact clause605 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause607 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause30 P h hp v2 v1 v3 v5 v6
  · exact clause131 P h v0 hp v1 v4 v5

private theorem clause608 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause22 P h v0 hp v1 v2 v5 v6
  · exact clause38 P h hp v3 v2 v4 v6 v7

private theorem clause609 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause608 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause607 P h v1 v2 v3 v4 v5 hp v6

private theorem clause610 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v4
  · exact clause609 P h hp v0 v1 v2 v3 v4 v5

private theorem clause611 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 8 = -1) (v10 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause27 P h v0 v2 v1 v3 v7 hp
  · exact clause170 P h v1 v2 v4 v5 v6 v7 hp v8 v9 v10

private theorem clause612 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) (v10 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v10
  · exact clause611 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9

private theorem clause613 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) (v9 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v5
  · exact clause612 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause614 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v4 hp
  · exact clause613 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp

private theorem clause615 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause614 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause616 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause32 P h v2 v4 v3 v5 hp v7
  · exact clause23 P h v0 v2 v1 v3 v6 hp

private theorem clause617 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause616 P h v0 v1 hp v2 v3 v4 v6 v7
  · exact clause615 P h v1 hp v2 v5 v6 v7 v8 v9

private theorem clause618 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause610 P h v1 hp v2 v3 v5 v6
  · exact clause617 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause619 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v4
  · exact clause618 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause620 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause606 P h v1 v2 v3 v4 v5 hp v7 v8
  · exact clause619 P h v0 v1 v2 v5 hp v6 v7 v8

private theorem clause621 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause620 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause590 P h hp v2 v3 v4 v6 v7

private theorem clause622 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause50 P h v0 v2 v1 v3 hp v5
  · exact clause621 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause623 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause33 P h hp v3 v2 v4 v6 v7
  · exact clause27 P h v0 hp v1 v2 v5 v6

private theorem clause624 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v4
  · exact clause623 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause625 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause624 P h v0 v1 v2 v3 v4 hp v5
  · exact clause461 P h v2 v3 hp v5

private theorem clause626 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause456 P h hp v1 v2 v4
  · exact clause625 P h v0 hp v1 v2 v3 v4

private theorem clause627 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause559 P h v1 v2 v3 v4 hp v6
  · exact clause626 P h v0 v1 v2 hp v5

private theorem clause628 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause627 P h v0 v1 v2 v3 v4 hp v5
  · exact clause52 P h v1 v3 v2 v4 hp v5

private theorem clause629 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause622 P h v1 hp v2 v3 v4 v5 v6
  · exact clause628 P h v0 v1 hp v2 v3 v5

private theorem clause630 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause629 P h hp v0 v1 v2 v3 v4 v5
  · exact clause590 P h hp v1 v2 v3 v4 v5

private theorem clause631 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause558 P h hp v2 v3 v4 v5 v7 v8
  · exact clause27 P h v0 hp v1 v2 v6 v7

private theorem clause632 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause431 P h v0 v1 hp
  · exact clause631 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause633 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause44 P h v0 v2 v1 hp v5 v6
  · exact clause60 P h v2 v3 hp v4 v6 v7

private theorem clause634 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.lt 10 0 1 = true) (v7 : P.lt 10 0 2 = true) (v8 : P.sgn 0 10 = 1) (v9 : P.sgn 0 5 = -1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 0 8 = -1) (v12 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause633 P h v1 v2 v3 v4 v5 v10 hp v11
  · exact clause170 P h v0 v1 v6 v7 v8 v9 v10 hp v11 v12

private theorem clause635 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.lt 10 0 1 = true) (v7 : P.lt 10 0 2 = true) (v8 : P.sgn 0 10 = 1) (v9 : P.sgn 0 5 = -1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 0 8 = -1) (v12 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause23 P h v0 hp v1 v2 v9 v10
  · exact clause634 P h v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause636 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.lt 10 0 1 = true) (v7 : P.lt 10 0 2 = true) (v8 : P.sgn 0 10 = 1) (v9 : P.sgn 0 5 = -1) (v10 : P.sgn 0 8 = -1) (v11 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause632 P h v0 v1 v2 v3 v4 v5 hp v10
  · exact clause635 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11

private theorem clause637 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.lt 10 0 1 = true) (v7 : P.lt 10 0 2 = true) (v8 : P.sgn 0 10 = 1) (v9 : P.sgn 0 8 = -1) (v10 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause431 P h v0 v1 hp
  · exact clause636 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause638 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.lt 10 0 1 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) (v10 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v10
  · exact clause637 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9

private theorem clause639 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) (v9 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause630 P h hp v3 v4 v6 v7 v8
  · exact clause638 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause640 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause639 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause590 P h hp v2 v3 v5 v6 v7

private theorem clause641 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v5 hp
  · exact clause640 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause642 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause641 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause643 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause34 P h v0 v2 v1 v3 v6 hp
  · exact clause58 P h v2 v4 v3 v5 hp v7

private theorem clause644 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause60 P h v2 v4 v3 v5 hp v7
  · exact clause35 P h v0 v2 v1 v3 v6 hp

private theorem clause645 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause643 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause644 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause646 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause645 P h hp v2 v3 v4 v5 v7 v8
  · exact clause26 P h v0 hp v1 v2 v6 v7

private theorem clause647 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause431 P h v0 v1 hp
  · exact clause646 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause648 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause647 P h v0 v1 hp v2 v3 v4 v6 v7
  · exact clause642 P h v0 hp v3 v4 v5 v7 v8

private theorem clause649 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause630 P h hp v2 v3 v4 v6 v7
  · exact clause648 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause650 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause649 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause590 P h hp v1 v2 v3 v5 v6

private theorem clause651 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v7
  · exact clause245 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause652 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause651 P h v1 hp v2 v3 v4 v5 v6 v7
  · exact clause374 P h v0 v1 hp v4

private theorem clause653 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v3 hp
  · exact clause652 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause654 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause653 P h v0 v1 hp v2 v3 v4 v5

private theorem clause655 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause42 P h v0 v2 v1 hp v5 v6
  · exact clause60 P h v2 v3 hp v4 v6 v7

private theorem clause656 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause22 P h v0 hp v1 v2 v6 v7
  · exact clause655 P h hp v2 v3 v4 v5 v7 v8 v9

private theorem clause657 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 0 8 = -1) (v10 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause656 P h v0 v1 v2 v3 v4 v5 v7 v8 hp v9
  · exact clause654 P h v0 v3 v6 hp v9 v10

private theorem clause658 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 8 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause431 P h v0 v1 hp
  · exact clause657 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9

private theorem clause659 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause658 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause650 P h v0 v4 v5 v6 hp v7 v8

private theorem clause660 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause659 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause642 P h v0 hp v3 v4 v5 v6 v7

private theorem clause661 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause630 P h hp v2 v3 v4 v5 v6
  · exact clause660 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause662 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause661 P h v0 hp v1 v2 v3 v4 v5
  · exact clause590 P h hp v1 v2 v3 v4 v5

private theorem clause663 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause18 P h v0 hp v1 v2 v5 v6
  · exact clause42 P h hp v3 v2 v4 v6 v7

private theorem clause664 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause663 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause172 P h v0 v1 hp

private theorem clause665 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause34 P h hp v3 v2 v4 v6 v7
  · exact clause20 P h v0 hp v1 v2 v5 v6

private theorem clause666 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause664 P h v0 v1 v2 v3 v4 hp v6
  · exact clause665 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause667 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause666 P h v0 v1 v2 v3 v4 hp v5
  · exact clause172 P h v0 v1 hp

private theorem clause668 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause19 P h v0 hp v1 v2 v5 v6
  · exact clause44 P h hp v3 v2 v4 v6 v7

private theorem clause669 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause667 P h v0 v1 hp v2 v3 v6
  · exact clause668 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause670 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause669 P h v0 v1 v2 v3 hp v4 v5
  · exact clause172 P h v0 v1 hp

private theorem clause671 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause36 P h hp v3 v2 v4 v6 v7
  · exact clause21 P h v0 hp v1 v2 v5 v6

private theorem clause672 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause671 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause670 P h v0 v1 v3 v4 hp v6

private theorem clause673 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause667 P h v0 v1 hp v2 v3 v5
  · exact clause672 P h v0 v1 hp v2 v3 v4 v5

private theorem clause674 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause673 P h v0 v1 v2 hp v5 v6
  · exact clause60 P h v2 v3 hp v4 v6 v7

private theorem clause675 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause674 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause172 P h v0 v1 hp

private theorem clause676 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause18 P h v0 hp v1 v2 v5 v6
  · exact clause43 P h hp v3 v2 v4 v6 v7

private theorem clause677 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause676 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause410 P h v3 v4 hp v6

private theorem clause678 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause677 P h v0 v1 hp v2 v3 v4 v5
  · exact clause405 P h hp v2 v3 v5

private theorem clause679 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause58 P h v2 v3 hp v4 v6 v7
  · exact clause678 P h v0 v1 v2 hp v5 v6

private theorem clause680 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause675 P h v0 v1 v2 v3 v4 hp v6
  · exact clause679 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause681 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause680 P h v0 v1 v2 v3 v4 hp v5
  · exact clause172 P h v0 v1 hp

private theorem clause682 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause681 P h hp v0 v1 v2 v3 v5
  · exact clause662 P h hp v2 v3 v4 v5 v6

private theorem clause683 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause630 P h hp v1 v2 v3 v4 v5
  · exact clause682 P h v0 hp v1 v2 v3 v4 v5

private theorem clause684 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause683 P h hp v0 v1 v2 v3 v4
  · exact clause590 P h hp v0 v1 v2 v3 v4

private theorem clause685 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause72 P h v0 v2 v1 v3 hp v5
  · exact clause684 P h v0 v1 v4 hp v5

private theorem clause686 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause555 P h hp v0 v1 v2 v4
  · exact clause685 P h hp v0 v1 v2 v3 v4

private theorem clause687 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v1 v2 hp v3 v5 v4
  · exact clause686 P h v0 v1 hp v4 v5

private theorem clause688 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v5
  · exact clause687 P h v0 v1 v2 hp v3 v4

private theorem clause689 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v1 v3 hp
  · exact clause688 P h v0 v1 v2 v3 hp v4

private theorem clause690 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v3 hp
  · exact clause689 P h v0 v1 v2 v3 hp

private theorem clause691 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause690 P h v0 v1 hp v2

private theorem clause692 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause67 P h hp v3 v2 v4 v6 v7
  · exact clause53 P h v0 hp v1 v2 v5 v6

private theorem clause693 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause692 P h v0 v1 v2 v3 v4 v8 hp v9
  · exact clause176 P h v0 v1 v2 v5 v6 v7 v8 hp v9

private theorem clause694 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v3 v4 hp v5 v8 v6
  · exact clause693 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause695 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v8
  · exact clause694 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause696 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v2 v4
  · exact clause695 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause697 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v2 v4 hp
  · exact clause696 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause698 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v4 hp
  · exact clause697 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause699 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause698 P h v0 v1 v2 hp v3 v4

private theorem clause700 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause18 P h v0 v1 hp v2 v3 v4
  · exact clause390 P h v0 hp

private theorem clause701 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause700 P h hp v0 v1 v4 v5
  · exact clause361 P h hp v1 v2 v3 v4 v6

private theorem clause702 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause701 P h hp v0 v1 v2 v3 v4 v5
  · exact clause43 P h hp v1 v0 v2 v4 v5

private theorem clause703 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause699 P h hp v1 v2 v3 v6
  · exact clause702 P h v0 hp v1 v4 v5 v6

private theorem clause704 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause67 P h hp v3 v2 v4 v6 v7
  · exact clause59 P h v0 hp v1 v2 v5 v6

private theorem clause705 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause704 P h v0 v1 v2 v3 v4 v8 hp v9
  · exact clause185 P h v0 v1 v3 v5 v6 v7 v8 hp v9

private theorem clause706 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v3 v4 hp v5 v8 v6
  · exact clause705 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause707 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v8
  · exact clause706 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause708 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v2 v4
  · exact clause707 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause709 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v2 v4 hp
  · exact clause708 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause710 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v4 hp
  · exact clause709 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause711 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause710 P h v0 v1 v2 hp v3 v4

private theorem clause712 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause18 P h v0 v1 hp v2 v3 v4
  · exact clause390 P h v0 hp

private theorem clause713 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause431 P h v0 hp v3
  · exact clause24 P h v0 v1 hp v2 v3 v4

private theorem clause714 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause712 P h hp v0 v1 v2 v3
  · exact clause713 P h hp v0 v1 v2 v3

private theorem clause715 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause38 P h v0 v2 v1 hp v6 v7
  · exact clause703 P h v1 hp v3 v4 v5 v6 v7

private theorem clause716 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause714 P h hp v0 v4 v5
  · exact clause715 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause717 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause67 P h hp v3 v2 v4 v6 v7
  · exact clause51 P h v0 hp v1 v2 v5 v6

private theorem clause718 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause47 P h v0 hp v1 v2 v5 v6
  · exact clause73 P h hp v3 v2 v4 v6 v7

private theorem clause719 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause717 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause718 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause720 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v3 v4 hp v5 v8 v6
  · exact clause719 P h v0 v1 v2 v3 hp v7 v8

private theorem clause721 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 0 7 = 1) (v10 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause720 P h v2 hp v3 v4 v5 v6 v7 v9 v10
  · exact clause39 P h v0 v2 v1 hp v8 v9

private theorem clause722 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 0 9 = -1) (v10 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v10
  · exact clause721 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9

private theorem clause723 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 0 9 = -1) (v10 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause722 P h v0 v1 v2 v3 v4 v5 v6 v8 hp v9 v10
  · exact clause716 P h v1 v2 v4 v6 v7 v8 hp

private theorem clause724 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 9 = -1) (v9 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v3 v5
  · exact clause723 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause725 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v3 v5 hp
  · exact clause724 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8

private theorem clause726 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause714 P h hp v0 v5 v6
  · exact clause725 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause727 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v4 hp
  · exact clause726 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause728 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause727 P h v0 v1 v2 hp v3 v4 v5

private theorem clause729 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 9 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause42 P h v0 v2 v1 v3 v6 hp
  · exact clause711 P h v2 v3 v4 v5 hp

private theorem clause730 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause67 P h hp v3 v2 v4 v6 v7
  · exact clause61 P h v0 hp v1 v2 v5 v6

private theorem clause731 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = true) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause730 P h v0 v1 v2 v3 v4 v7 hp v8
  · exact clause268 P h v0 v1 v5 v6 v7 hp v8

private theorem clause732 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 1 = true) (v6 : P.lt 9 0 2 = true) (v7 : P.lt 10 0 1 = true) (v8 : P.lt 10 0 2 = true) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause731 P h v2 v3 v4 v5 v6 v7 v8 hp v10
  · exact clause43 P h v0 v2 v1 v3 v9 hp

private theorem clause733 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 1 = true) (v6 : P.lt 10 0 1 = true) (v7 : P.lt 10 0 2 = true) (v8 : P.sgn 0 10 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v5 v6 hp v7 v10 v8
  · exact clause732 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v9 v10

private theorem clause734 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause729 P h v0 v1 v2 hp v4 v7 v8
  · exact clause733 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause735 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 9 = -1) (v9 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v9
  · exact clause734 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8

private theorem clause736 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 9 = -1) (v9 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause728 P h v1 hp v3 v5 v6 v7
  · exact clause735 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9

private theorem clause737 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v2 v4
  · exact clause736 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause738 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v2 v4 hp
  · exact clause737 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause739 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause714 P h hp v0 v4 v5
  · exact clause738 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause740 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v3 hp
  · exact clause739 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause741 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause740 P h v0 v1 hp v2 v3 v4

private theorem clause742 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause67 P h hp v3 v2 v4 v6 v7
  · exact clause61 P h v0 hp v1 v2 v5 v6

private theorem clause743 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause742 P h v0 v1 v2 v3 v4 v6 hp v7
  · exact clause279 P h v0 v1 v2 v5 v6 hp v7

private theorem clause744 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause447 P h hp v0 v5 v6
  · exact clause743 P h hp v0 v1 v2 v3 v4 v6 v7

private theorem clause745 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause744 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause746 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause28 P h hp v1 v0 v2 v3 v4

private theorem clause747 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause508 P h hp v0 v1 v2 v3
  · exact clause746 P h hp v0 v1 v2 v3

private theorem clause748 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause34 P h v0 v2 v1 hp v7 v8
  · exact clause745 P h hp v3 v4 v5 v6 v8 v9

private theorem clause749 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause748 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause747 P h hp v0 v5 v6

private theorem clause750 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause711 P h v2 hp v3 v4 v6
  · exact clause35 P h v0 v2 v1 hp v5 v6

private theorem clause751 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause749 P h v1 v2 v3 v4 v5 v7 v8 hp v9
  · exact clause750 P h v0 v1 v2 v4 v6 v8 hp

private theorem clause752 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v4 v5 hp v6 v10 v7
  · exact clause751 P h v0 v1 v2 v3 v4 hp v7 v8 v9 v10

private theorem clause753 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause752 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause747 P h hp v0 v7 v8

private theorem clause754 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 0 9 = -1) (v9 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v9
  · exact clause753 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8

private theorem clause755 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause741 P h v0 v3 v5 v6 hp
  · exact clause754 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause756 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v2 v4
  · exact clause755 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause757 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v2 v4 hp
  · exact clause756 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause758 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v4 hp
  · exact clause757 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause759 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause758 P h v0 v1 v2 hp v3 v4

private theorem clause760 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause442 P h v0 v1 v4 v5 hp
  · exact clause699 P h v0 v1 v2 v3 hp

private theorem clause761 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause47 P h v0 hp v1 v2 v5 v6
  · exact clause73 P h hp v3 v2 v4 v6 v7

private theorem clause762 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause717 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause761 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause763 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 1 = true) (v6 : P.lt 9 0 2 = true) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause762 P h v2 v3 v4 v5 v6 hp v8
  · exact clause30 P h v0 v2 v1 v3 v7 hp

private theorem clause764 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 1 = true) (v6 : P.lt 10 0 1 = true) (v7 : P.lt 10 0 2 = true) (v8 : P.sgn 0 10 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v5 v6 hp v7 v10 v8
  · exact clause763 P h v0 v1 v2 v3 v4 v5 hp v9 v10

private theorem clause765 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause764 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v9 v10
  · exact clause760 P h v2 hp v4 v7 v8 v9

private theorem clause766 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause765 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause747 P h hp v0 v7 v8

private theorem clause767 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 0 9 = -1) (v9 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v9
  · exact clause766 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8

private theorem clause768 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause767 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause759 P h v0 hp v2 v4 v5

private theorem clause769 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause741 P h v0 v2 v4 v5 hp
  · exact clause768 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause770 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v1 v3
  · exact clause769 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause771 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v1 v3 hp
  · exact clause770 P h v0 v1 v2 v3 v4 hp v5

private theorem clause772 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v3 hp
  · exact clause771 P h v0 v1 v2 v3 v4 hp

private theorem clause773 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause772 P h v0 v1 hp v2 v3

private theorem clause774 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause47 P h v0 hp v1 v2 v5 v6
  · exact clause73 P h hp v3 v2 v4 v6 v7

private theorem clause775 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause717 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause774 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause776 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v3 v4 hp v5 v8 v6
  · exact clause775 P h v0 v1 v2 v3 hp v7 v8

private theorem clause777 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v8
  · exact clause776 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause778 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v2 v4
  · exact clause777 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause779 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v2 v4 hp
  · exact clause778 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause780 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v4 hp
  · exact clause779 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause781 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause780 P h v0 v1 v2 hp v3 v4

private theorem clause782 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause25 P h hp v1 v0 v2 v3 v4

private theorem clause783 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause600 P h hp v0 v2 v3 v4 v5 v6
  · exact clause782 P h hp v0 v1 v4 v5

private theorem clause784 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause783 P h hp v0 v1 v2 v3 v4 v5
  · exact clause40 P h hp v1 v0 v2 v4 v5

private theorem clause785 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause781 P h v1 v2 v3 v4 hp
  · exact clause784 P h v0 v1 v2 v5 v6 hp

private theorem clause786 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause773 P h hp v2 v3 v4
  · exact clause785 P h hp v0 v1 v2 v3 v4 v5

private theorem clause794 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause21 P h v0 v1 hp v2 v3 v4
  · exact clause390 P h v0 hp

private theorem clause795 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause794 P h hp v0 v1 v2 v3
  · exact clause517 P h hp v0 v1 v2 v3

private theorem clause796 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause795 P h v0 v1 v4 hp
  · exact clause40 P h v0 v2 v1 v3 hp v5

private theorem clause797 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause32 P h hp v1 v0 v2 v4 v5
  · exact clause796 P h hp v0 v1 v2 v3 v5

private theorem clause798 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause797 P h v0 v1 v2 v5 hp v6
  · exact clause786 P h v1 v2 v3 v4 v5 hp

private theorem clause799 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause781 P h v1 v2 v3 v4 hp
  · exact clause798 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause800 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause773 P h hp v2 v3 v4
  · exact clause799 P h hp v0 v1 v2 v3 v4

private theorem clause801 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause25 P h v0 v2 v1 v3 hp v4
  · exact clause448 P h v1 hp

private theorem clause802 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause801 P h hp v0 v1 v2 v3

private theorem clause803 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause19 P h hp v1 v0 v2 v3 v4
  · exact clause431 P h hp v0 v3

private theorem clause804 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause803 P h hp v0 v1 v2 v3
  · exact clause802 P h hp v0 v1 v3

private theorem clause805 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause36 P h v0 v2 v1 v3 hp v5
  · exact clause804 P h v0 v1 v4 hp

private theorem clause806 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause21 P h v0 v1 hp v2 v3 v4
  · exact clause390 P h v0 hp

private theorem clause807 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause806 P h hp v0 v1 v2 v3
  · exact clause517 P h hp v0 v1 v2 v3

private theorem clause808 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause807 P h v0 v1 v4 hp
  · exact clause44 P h v0 v2 v1 v3 hp v5

private theorem clause809 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause805 P h hp v0 v1 v2 v3 v4
  · exact clause808 P h hp v0 v1 v2 v3 v4

private theorem clause810 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause809 P h v0 v1 v2 v5 hp
  · exact clause711 P h v1 v2 v3 v4 hp

private theorem clause811 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause800 P h hp v1 v2 v3 v4
  · exact clause810 P h v0 hp v1 v2 v3 v4

private theorem clause812 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause773 P h hp v1 v2 v3
  · exact clause811 P h hp v0 v1 v2 v3

private theorem clause823 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause67 P h hp v3 v2 v4 v6 v7
  · exact clause61 P h v0 hp v1 v2 v5 v6

private theorem clause824 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause823 P h v0 v1 v2 v3 v4 v6 hp v7
  · exact clause279 P h v0 v1 v2 v5 v6 hp v7

private theorem clause825 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.lt 10 0 1 = true) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause824 P h v1 v2 v3 v4 v5 v6 hp v7
  · exact clause405 P h v0 v1 v2 hp

private theorem clause826 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause825 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause827 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause699 P h hp v1 v3 v5 v6
  · exact clause826 P h v0 hp v1 v2 v3 v4 v7

private theorem clause828 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause745 P h v1 v2 v3 v4 v6 hp v7
  · exact clause827 P h v0 v1 v2 v3 v4 v5 hp v7

private theorem clause829 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v3 v4 hp v5 v8 v6
  · exact clause828 P h v0 v1 v2 v3 hp v6 v7 v8

private theorem clause830 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v8
  · exact clause829 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause831 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause812 P h hp v2 v4 v5
  · exact clause830 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause832 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause773 P h hp v1 v3 v4
  · exact clause831 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause833 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v0 v2
  · exact clause832 P h hp v0 v1 v2 v3 v4 v5

private theorem clause834 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v0 v2 hp
  · exact clause833 P h v0 v1 v2 v3 hp v4

private theorem clause835 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v2 hp
  · exact clause834 P h v0 v1 v2 v3 hp

private theorem clause836 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause835 P h v0 hp v1 v2

private theorem clause837 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v3
  · exact clause374 P h hp v1 v2 v4

private theorem clause838 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause837 P h hp v0 v1 v2 v3
  · exact clause448 P h hp v2

private theorem clause839 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause699 P h hp v0 v1 v2 v4
  · exact clause838 P h hp v0 v3 v4

private theorem clause840 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause836 P h v1 v2 hp
  · exact clause839 P h v0 v1 v2 hp v3

private theorem clause841 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v3
  · exact clause23 P h hp v1 v0 v2 v3 v4

private theorem clause842 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause32 P h v1 v3 v2 v4 hp v6
  · exact clause841 P h v0 v1 v2 v5 hp

private theorem clause843 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause842 P h hp v0 v1 v2 v3 v4 v5
  · exact clause448 P h hp v4

private theorem clause844 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause27 P h v0 v2 v1 v3 v6 hp
  · exact clause40 P h v2 v4 v3 v5 hp v7

private theorem clause845 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v5
  · exact clause844 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause846 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause843 P h hp v1 v2 v3 v4 v5
  · exact clause845 P h v0 hp v1 v2 v3 v4 v5

private theorem clause847 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause846 P h hp v0 v1 v2 v3 v4
  · exact clause448 P h hp v3

private theorem clause848 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause610 P h v0 hp v1 v2 v3 v4
  · exact clause847 P h hp v1 v2 v3 v4

private theorem clause849 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause848 P h hp v0 v1 v2 v3
  · exact clause448 P h hp v2

private theorem clause850 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause849 P h hp v0 v3 v4
  · exact clause711 P h hp v0 v1 v2 v4

private theorem clause851 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause850 P h hp v0 v1 v2 v3
  · exact clause840 P h hp v0 v1 v3

private theorem clause852 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause836 P h v0 v1 hp
  · exact clause851 P h v0 v1 hp v2

private theorem clause853 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause33 P h hp v3 v2 v4 v6 v7
  · exact clause27 P h v0 hp v1 v2 v5 v6

private theorem clause854 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause853 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause461 P h v3 v4 hp v6

private theorem clause855 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause456 P h hp v2 v3 v5
  · exact clause854 P h v0 v1 hp v2 v3 v4 v5

private theorem clause856 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v3
  · exact clause855 P h hp v0 v1 v2 v3 v4

private theorem clause857 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause781 P h v1 hp v2 v3 v5
  · exact clause856 P h v0 v1 hp v4 v5

private theorem clause858 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause857 P h hp v0 v1 v2 v3 v4
  · exact clause448 P h hp v3

private theorem clause859 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause858 P h v0 v1 v2 v3 hp
  · exact clause852 P h v1 v2 hp

private theorem clause860 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause836 P h v1 v2 hp
  · exact clause859 P h v0 v1 v2 hp

private theorem clause861 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v3
  · exact clause27 P h hp v1 v0 v2 v3 v4

private theorem clause862 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause36 P h hp v2 v1 v3 v5 v6
  · exact clause861 P h v0 hp v1 v4 v5

private theorem clause863 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause862 P h hp v0 v1 v2 v3 v4 v5
  · exact clause448 P h hp v3

private theorem clause864 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause23 P h v0 hp v1 v2 v5 v6
  · exact clause44 P h hp v3 v2 v4 v6 v7

private theorem clause865 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause863 P h v2 v3 v4 v5 hp v6
  · exact clause864 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause866 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v4
  · exact clause865 P h hp v0 v1 v2 v3 v4 v5

private theorem clause867 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause866 P h v0 v1 v2 hp v6 v7
  · exact clause826 P h v1 v2 hp v3 v4 v5 v8

private theorem clause868 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause867 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause448 P h hp v5

private theorem clause869 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause67 P h hp v3 v2 v4 v6 v7
  · exact clause61 P h v0 hp v1 v2 v5 v6

private theorem clause870 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause869 P h v0 v1 v2 v3 v4 v6 hp v7
  · exact clause279 P h v0 v1 v2 v5 v6 hp v7

private theorem clause871 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause870 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause872 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause34 P h hp v2 v1 v3 v5 v6
  · exact clause131 P h v0 hp v1 v4 v5

private theorem clause873 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause872 P h hp v0 v1 v2 v3 v4 v5
  · exact clause448 P h hp v3

private theorem clause874 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause22 P h v0 hp v1 v2 v5 v6
  · exact clause42 P h hp v3 v2 v4 v6 v7

private theorem clause875 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause874 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause873 P h v2 v3 v4 v5 hp v6

private theorem clause876 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.lt 9 0 1 = true) (v6 : P.lt 9 0 2 = true) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause875 P h v0 v1 v2 v3 hp v7 v8
  · exact clause871 P h v3 hp v4 v5 v6 v8 v9

private theorem clause877 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause876 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause868 P h hp v2 v3 v4 v5 v6 v7 v8

private theorem clause878 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v5
  · exact clause877 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause879 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause77 P h v3 v4 hp v5 v9 v6
  · exact clause878 P h v0 v1 v2 v3 hp v7 v8 v9

private theorem clause880 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause879 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause448 P h hp v6

private theorem clause881 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) (v8 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause299 P h hp v8
  · exact clause880 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause882 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause860 P h hp v1 v3
  · exact clause881 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause883 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause882 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause852 P h v1 v3 hp

private theorem clause884 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause836 P h v1 v3 hp
  · exact clause883 P h v0 v1 v2 v3 hp v4 v5

private theorem clause885 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause691 P h hp v0 v2
  · exact clause884 P h hp v0 v1 v2 v3 v4

private theorem clause886 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause313 P h v0 v2 hp
  · exact clause885 P h v0 v1 v2 hp v3

private theorem clause887 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v2 hp
  · exact clause886 P h v0 v1 v2 hp

private theorem clause888 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause887 P h v0 hp v1

private theorem clause889 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v3
  · exact clause22 P h hp v1 v0 v2 v3 v4

private theorem clause890 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause889 P h hp v0 v1 v2 v3
  · exact clause448 P h hp v2

private theorem clause891 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause714 P h v0 v1 hp v2
  · exact clause890 P h v0 v1 hp v2

private theorem clause892 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause891 P h hp v0 v3
  · exact clause42 P h hp v1 v0 v2 v3 v4

private theorem clause893 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause747 P h v0 v1 hp v4
  · exact clause873 P h v1 v2 v3 hp v4 v5

private theorem clause894 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause34 P h hp v1 v0 v2 v3 v4
  · exact clause893 P h hp v0 v1 v2 v3 v4

private theorem clause895 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause892 P h v0 v1 v2 hp v3
  · exact clause894 P h v0 v1 v2 hp v3

private theorem clause896 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause21 P h v0 v1 hp v2 v3 v4
  · exact clause390 P h v0 hp

private theorem clause897 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause896 P h hp v0 v1 v2 v3
  · exact clause517 P h hp v0 v1 v2 v3

private theorem clause898 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause897 P h v0 v1 v4 hp
  · exact clause44 P h v0 v2 v1 v3 hp v5

private theorem clause899 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause805 P h hp v0 v1 v2 v3 v4
  · exact clause898 P h hp v0 v1 v2 v3 v4

private theorem clause900 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause895 P h hp v0 v1 v3
  · exact clause899 P h hp v0 v1 v2 v3

private theorem clause901 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause23 P h v0 hp v1 v2 v5 v6
  · exact clause44 P h hp v3 v2 v4 v6 v7

private theorem clause902 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v4
  · exact clause901 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause903 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause863 P h v1 v2 v3 v4 hp v5
  · exact clause902 P h v0 v1 v2 v3 v4 hp v5

private theorem clause904 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause903 P h hp v0 v1 v2 v3 v4
  · exact clause448 P h hp v3

private theorem clause905 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause900 P h v1 v2 hp v3
  · exact clause904 P h v0 v1 v2 hp v3

private theorem clause906 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause895 P h hp v0 v1 v2
  · exact clause905 P h hp v0 v1 v2

private theorem clause915 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause108 P h v2 v4 hp v3 v0 v1
  · exact clause109 P h v2 v4 hp v3 v0

private theorem clause916 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause915 P h v0 v1 v2 v3 hp
  · exact clause107 P h v2 hp v3 v0

private theorem clause917 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 2 3
  · exact clause916 P h v0 hp v1 v3
  · exact clause95 P h hp v2 v3

private theorem clause918 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause92 P h v1 v3 v0 v2 hp v5
  · exact clause917 P h v1 v4 v5 hp

private theorem clause919 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause918 P h hp v1 v2 v3 v4 v5
  · exact clause4 P h v0 hp v1

private theorem clause920 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause919 P h v0 hp v2 v3 v5 v6
  · exact clause78 P h v0 v1 hp v3 v5 v4

private theorem clause921 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 10 0 2 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause920 P h v0 v1 hp v2 v3 v4 v5
  · exact clause5 P h v1 hp v2

private theorem clause922 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 10 0 2 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause921 P h v0 v1 v2 v3 v4 hp
  · exact clause118 P h v3 hp

private theorem clause923 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause922 P h v0 v1 hp v2 v3
  · exact clause10 P h v1 hp v2

private theorem clause924 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause313 P h v0 hp v2
  · exact clause923 P h v0 v1 hp v2

private theorem clause925 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause924 P h v0 hp v1

private theorem clause926 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause56 P h v0 hp v1 v2 v5 v6
  · exact clause72 P h hp v3 v2 v4 v6 v7

private theorem clause927 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause926 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause871 P h v0 v1 hp v2 v3 v4 v6

private theorem clause928 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v8 v5
  · exact clause927 P h v0 v1 v2 hp v6 v7 v8

private theorem clause929 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause928 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause291 P h v0 v1 v3 v6 hp v7

private theorem clause930 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause929 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause10 P h v3 hp v4

private theorem clause931 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause906 P h v0 hp v4
  · exact clause930 P h v0 hp v1 v2 v3 v4 v5

private theorem clause932 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v1 hp
  · exact clause931 P h v0 v1 v2 v3 v4 hp

private theorem clause933 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v1 hp
  · exact clause932 P h v0 v1 v2 hp v3

private theorem clause934 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause933 P h v0 v1 hp v2

private theorem clause935 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause33 P h hp v3 v2 v4 v6 v7
  · exact clause27 P h v0 hp v1 v2 v5 v6

private theorem clause936 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v4
  · exact clause935 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause937 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause936 P h v0 v1 v2 v3 v4 hp v5
  · exact clause461 P h v2 v3 hp v5

private theorem clause938 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause456 P h hp v1 v2 v4
  · exact clause937 P h v0 hp v1 v2 v3 v4

private theorem clause939 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause938 P h hp v0 v1 v2 v3
  · exact clause448 P h hp v2

private theorem clause940 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause72 P h v2 v4 v3 v5 hp v7
  · exact clause50 P h v0 v2 v1 v3 v6 hp

private theorem clause941 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause555 P h hp v2 v3 v4 v6
  · exact clause940 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause942 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v3 v4 hp v5 v8 v6
  · exact clause941 P h v0 v1 v2 v3 hp v7 v8

private theorem clause943 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause942 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause10 P h v4 hp v5

private theorem clause944 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v3 hp
  · exact clause943 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause945 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v3 hp
  · exact clause944 P h v0 v1 v2 v3 v4 hp v5

private theorem clause946 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause945 P h v0 v1 v2 v3 hp v4

private theorem clause947 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause47 P h v0 hp v1 v2 v5 v6
  · exact clause73 P h hp v3 v2 v4 v6 v7

private theorem clause948 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause717 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause947 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause949 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause946 P h v0 v1 hp v2 v4
  · exact clause948 P h v0 v1 hp v2 v3 v4 v5

private theorem clause950 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v7 v5
  · exact clause949 P h v0 v1 v2 hp v6 v7

private theorem clause951 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause950 P h v0 hp v1 v2 v3 v4 v6 v7
  · exact clause939 P h v0 hp v5 v6

private theorem clause952 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause951 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause10 P h v2 hp v3

private theorem clause953 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause952 P h hp v0 v1 v2 v3 v4 v5
  · exact clause934 P h hp v0 v4

private theorem clause954 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v0 hp
  · exact clause953 P h v0 v1 v2 v3 v4 hp

private theorem clause955 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v0 hp
  · exact clause954 P h v0 v1 hp v2 v3

private theorem clause956 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause955 P h v0 hp v1 v2

private theorem clause957 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause66 P h hp v3 v2 v4 v6 v7
  · exact clause58 P h v0 hp v1 v2 v5 v6

private theorem clause958 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause957 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause159 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause959 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v8 v5
  · exact clause958 P h v0 v1 v2 hp v6 v7 v8

private theorem clause960 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause959 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause10 P h v3 hp v4

private theorem clause961 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v2 hp
  · exact clause960 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause962 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v2 hp
  · exact clause961 P h v0 v1 v2 v3 hp v4 v5

private theorem clause963 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause962 P h v0 v1 v2 hp v3 v4

private theorem clause964 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v7 v5
  · exact clause72 P h v0 v2 v1 hp v6 v7

private theorem clause965 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 8 = 1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause964 P h v2 hp v3 v4 v5 v6 v8 v9
  · exact clause59 P h v0 v2 v1 hp v7 v8

private theorem clause966 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause965 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause10 P h v4 hp v5

private theorem clause967 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause966 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause963 P h v0 v1 v3 v6 hp

private theorem clause968 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v3 hp
  · exact clause967 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause969 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v3 hp
  · exact clause968 P h v0 v1 v2 v3 v4 hp v5

private theorem clause970 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause969 P h v0 v1 v2 v3 hp v4

private theorem clause971 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause54 P h v0 v2 v1 hp v5 v6
  · exact clause67 P h v2 v3 hp v4 v6 v7

private theorem clause972 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause971 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause970 P h v0 v1 hp v2 v4

private theorem clause973 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause972 P h v0 v1 v2 v3 v4 hp v5
  · exact clause963 P h v0 v1 v2 v4 hp

private theorem clause974 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v7 v5
  · exact clause973 P h v0 v1 v2 hp v6 v7

private theorem clause975 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause849 P h hp v0 v5 v6
  · exact clause974 P h hp v0 v1 v2 v3 v4 v6 v7

private theorem clause976 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause975 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause10 P h v2 hp v3

private theorem clause977 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause956 P h v1 v4 hp
  · exact clause976 P h v0 v1 v2 v3 v4 hp v5

private theorem clause978 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v1 hp
  · exact clause977 P h v0 v1 v2 v3 v4 hp

private theorem clause979 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v1 hp
  · exact clause978 P h v0 v1 v2 hp v3

private theorem clause980 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause979 P h v0 v1 hp v2

private theorem clause981 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause67 P h v2 v4 v3 v5 hp v7
  · exact clause49 P h v0 v2 v1 v3 v6 hp

private theorem clause982 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause555 P h v2 hp v3 v4 v6
  · exact clause981 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause983 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v3 v4 hp v5 v8 v6
  · exact clause982 P h v0 v1 v2 v3 hp v7 v8

private theorem clause984 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause983 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause10 P h v4 hp v5

private theorem clause985 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v3 hp
  · exact clause984 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause986 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause840 P h v1 v3 hp v5
  · exact clause985 P h v0 v1 v2 v3 v4 hp v5

private theorem clause987 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause986 P h v0 v1 v2 v3 hp v4

private theorem clause988 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause53 P h v0 v2 v1 v3 v7 hp
  · exact clause272 P h v2 v3 v4 v5 v6 hp v8

private theorem clause989 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 10 0 1 = true) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause988 P h v0 v1 v2 v3 v4 v5 hp v7 v8
  · exact clause10 P h v5 hp v6

private theorem clause990 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause987 P h v0 v1 hp v3 v6
  · exact clause989 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause991 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v3 hp
  · exact clause990 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause992 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause840 P h v1 v3 hp v5
  · exact clause991 P h v0 v1 v2 v3 v4 hp v5

private theorem clause993 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause992 P h v0 v1 v2 v3 hp v4

private theorem clause994 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 0 1 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause72 P h v2 v4 v3 v5 hp v7
  · exact clause52 P h v0 v2 v1 v3 v6 hp

private theorem clause995 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause994 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause993 P h v0 v1 hp v3 v5

private theorem clause996 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause987 P h v0 v1 hp v2 v4
  · exact clause995 P h v0 v1 hp v2 v3 v4 v5

private theorem clause997 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v7 v5
  · exact clause996 P h v0 v1 v2 hp v6 v7

private theorem clause998 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause997 P h hp v2 v3 v4 v5 v6 v8 v9
  · exact clause346 P h v0 v1 hp v2 v7 v8

private theorem clause999 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause998 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause10 P h v4 hp v5

private theorem clause1000 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause172 P h hp v0 v5
  · exact clause999 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause1001 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause980 P h hp v1 v4
  · exact clause1000 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1002 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause956 P h v1 v4 hp
  · exact clause1001 P h v0 v1 v2 v3 v4 hp v5

private theorem clause1003 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v1 hp
  · exact clause1002 P h v0 v1 v2 v3 v4 hp

private theorem clause1004 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 5 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v1 hp
  · exact clause1003 P h v0 v1 v2 hp v3

private theorem clause1005 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause1004 P h hp v0 v1 v2
  · exact clause448 P h hp v2

private theorem clause1006 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1005 P h v0 hp v1

private theorem clause1007 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause30 P h hp v2 v1 v3 v5 v6
  · exact clause508 P h v0 hp v1 v4 v5

private theorem clause1008 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause18 P h v0 hp v1 v2 v5 v6
  · exact clause38 P h hp v3 v2 v4 v6 v7

private theorem clause1009 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause1008 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause1007 P h v1 v2 v3 v4 v5 hp v6

private theorem clause1010 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause1009 P h hp v0 v1 v2 v3 v4 v5
  · exact clause431 P h hp v0 v4

private theorem clause1011 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause32 P h v2 v4 v3 v5 hp v7
  · exact clause19 P h v0 v2 v1 v3 v6 hp

private theorem clause1012 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause1011 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause796 P h hp v2 v3 v4 v5 v6

private theorem clause1013 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause1010 P h v1 hp v2 v3 v4 v5
  · exact clause1012 P h v0 v1 hp v2 v3 v4 v5

private theorem clause1014 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause1013 P h hp v0 v1 v2 v3 v4
  · exact clause431 P h hp v0 v3

private theorem clause1015 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause24 P h v0 v2 v1 hp v5 v6
  · exact clause32 P h v2 v3 hp v4 v6 v7

private theorem clause1016 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause1015 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause200 P h v0 v1 v3 v4 v5 hp v6

private theorem clause1017 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause1016 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1018 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause1014 P h hp v1 v2 v3 v4
  · exact clause1017 P h hp v0 v1 v2 v3 v4

private theorem clause1019 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause38 P h v2 v4 v3 v5 hp v7
  · exact clause200 P h v0 v1 v4 v5 v6 hp v7

private theorem clause1020 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause1019 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause796 P h v2 hp v3 v4 v5 v6

private theorem clause1021 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause1020 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1022 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause1018 P h hp v1 v2 v3 v4
  · exact clause1021 P h v0 hp v1 v2 v3 v4

private theorem clause1023 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause1014 P h hp v0 v1 v2 v3
  · exact clause1022 P h hp v0 v1 v2 v3

private theorem clause1024 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause50 P h v0 v2 v1 v3 hp v5
  · exact clause1023 P h v0 v1 v4 hp

private theorem clause1025 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1024 P h v0 hp v1 v2 v3 v4
  · exact clause559 P h v0 hp v1 v2 v3 v4

private theorem clause1026 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause72 P h v1 v3 v2 v4 hp v6
  · exact clause1025 P h v0 v1 v2 v5 hp

private theorem clause1027 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause555 P h hp v1 v2 v3 v5
  · exact clause1026 P h v0 hp v1 v2 v3 v4 v5

private theorem clause1028 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v7 v5
  · exact clause1027 P h v0 v1 v2 hp v6 v7

private theorem clause1029 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1028 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause10 P h v3 hp v4

private theorem clause1030 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1029 P h v0 v1 v2 v3 v4 hp v5
  · exact clause1006 P h v2 hp

private theorem clause1031 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v2 hp
  · exact clause1030 P h v0 v1 v2 v3 v4 hp

private theorem clause1032 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v2 hp
  · exact clause1031 P h v0 v1 v2 v3 hp

private theorem clause1033 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = true) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1032 P h v0 v1 v2 hp

private theorem clause1034 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause38 P h v2 v4 v3 v5 hp v7
  · exact clause200 P h v0 v1 v4 v5 v6 hp v7

private theorem clause1035 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause1034 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause796 P h v2 hp v3 v4 v5 v6

private theorem clause1036 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause390 P h hp v0
  · exact clause1035 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1037 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause1018 P h hp v1 v2 v3 v4
  · exact clause1036 P h v0 hp v1 v2 v3 v4

private theorem clause1038 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause1014 P h hp v0 v1 v2 v3
  · exact clause1037 P h hp v0 v1 v2 v3

private theorem clause1039 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause47 P h v0 hp v1 v2 v5 v6
  · exact clause73 P h hp v3 v2 v4 v6 v7

private theorem clause1040 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause717 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause1039 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause1041 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v3 v4 hp v5 v8 v6
  · exact clause1040 P h v0 v1 v2 v3 hp v7 v8

private theorem clause1042 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1041 P h v0 v1 v2 v3 v4 v5 v6 hp v8
  · exact clause1038 P h v0 v1 v7 hp

private theorem clause1043 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1042 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause10 P h v4 hp v5

private theorem clause1044 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1033 P h v0 hp v2
  · exact clause1043 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause1045 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1044 P h v0 v1 v2 v3 v4 hp v5
  · exact clause980 P h v1 v2 hp

private theorem clause1046 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v2 hp
  · exact clause1045 P h v0 v1 v2 v3 v4 hp

private theorem clause1047 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause860 P h v0 v2 hp
  · exact clause1046 P h v0 v1 v2 v3 hp

private theorem clause1048 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1047 P h v0 v1 v2 hp

private theorem clause1049 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause447 P h v0 v1 v4 hp
  · exact clause993 P h v0 v1 v2 v3 hp

private theorem clause1050 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1048 P h v0 hp v2
  · exact clause1049 P h v0 hp v1 v2 v3

private theorem clause1051 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1033 P h v0 hp v1
  · exact clause1050 P h v0 hp v1 v2

private theorem clause1052 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 9 0 1 = true) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1051 P h v0 v1 hp
  · exact clause1006 P h v1 hp

private theorem clause1053 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause712 P h v0 hp v1 v4 v5
  · exact clause43 P h hp v2 v1 v3 v5 v6

private theorem clause1054 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause1053 P h v0 v1 v2 v3 v4 hp v5
  · exact clause410 P h v2 v3 hp v5

private theorem clause1055 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause1054 P h v0 hp v1 v2 v3 v4
  · exact clause405 P h hp v1 v2 v4

private theorem clause1056 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause1055 P h hp v0 v1 v2 v3
  · exact clause374 P h hp v0 v1 v3

private theorem clause1057 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 0 5 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause934 P h v0 v2 hp
  · exact clause1056 P h v0 v1 v3 hp

private theorem clause1058 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1052 P h hp v1
  · exact clause1057 P h hp v0 v1 v2

private theorem clause1059 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 1 = true) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1058 P h v0 v1 hp
  · exact clause1006 P h v1 hp

private theorem clause1060 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 9 0 1 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause54 P h v0 v2 v1 hp v5 v6
  · exact clause67 P h v2 v3 hp v4 v6 v7

private theorem clause1061 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1060 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause970 P h v0 v1 hp v2 v4

private theorem clause1062 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1061 P h v0 v1 v2 v3 v4 hp v5
  · exact clause963 P h v0 v1 v2 v4 hp

private theorem clause1063 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause76 P h v2 v3 hp v4 v7 v5
  · exact clause1062 P h v0 v1 v2 hp v6 v7

private theorem clause1064 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause934 P h v0 v2 hp
  · exact clause1063 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause1065 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = true) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1064 P h v0 v1 v2 v3 hp v4 v5
  · exact clause10 P h v3 hp v4

private theorem clause1066 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1065 P h v0 hp v1 v2 v3 v4
  · exact clause1059 P h hp v1

private theorem clause1067 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1052 P h hp v0
  · exact clause1066 P h hp v0 v1 v2 v3

private theorem clause1068 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause925 P h v0 hp
  · exact clause1067 P h v0 v1 v2 hp

private theorem clause1069 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 10 0 1 = true) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause888 P h v0 hp
  · exact clause1068 P h v0 v1 hp

private theorem clause1070 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1069 P h v0 hp

private theorem clause1071 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause113 P h hp v5
  · exact clause74 P h v0 v2 v1 v3 v4 hp

private theorem clause1072 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1071 P h v0 v1 v2 v3 v4 hp
  · exact clause299 P h v3 hp

private theorem clause1073 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 10 0 2 = false) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1072 P h hp v0 v1 v2 v3
  · exact clause1070 P h hp

private theorem clause1074 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1073 P h v0 hp v1 v2

private theorem clause1075 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause75 P h v0 v2 v1 v3 v4 hp
  · exact clause10 P h v2 v3 hp

private theorem clause1076 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1074 P h v1 hp v3
  · exact clause1075 P h v0 v1 v2 hp v3

private theorem clause1077 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause64 P h v0 v2 v1 hp v4 v5
  · exact clause1076 P h v2 hp v3 v5

private theorem clause1078 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1077 P h v0 v1 hp v2 v3 v4
  · exact clause1070 P h hp

private theorem clause1079 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1078 P h v0 v1 hp v2 v3

private theorem clause1080 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 3 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause112 P h hp v2 v3 v0
  · exact clause82 P h v0 v1 v2 hp

private theorem clause1081 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause1080 P h hp v1 v2 v4
  · exact clause109 P h v2 v4 hp v3 v0

private theorem clause1082 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause1081 P h v0 v1 v2 v3 hp
  · exact clause107 P h v2 hp v3 v0

private theorem clause1083 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 10 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause93 P h v0 v2 hp v1 v6 v5
  · exact clause110 P h v3 v6 v0 v4 hp

private theorem clause1084 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 1 2 = false) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 1 9 (by decide) with hp | hp
  · exact clause111 P h v4 v6 v1 hp v0
  · exact clause1083 P h v1 v2 v3 v4 hp v5 v6

private theorem clause1085 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 10 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause1084 P h v0 v1 hp v2 v3 v4 v5
  · exact clause89 P h v2 hp v4

private theorem clause1086 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause1085 P h v0 v1 v2 v4 v5 hp
  · exact clause1082 P h v1 v3 v4 hp

private theorem clause1087 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause113 P h v3 hp
  · exact clause1086 P h v0 v1 v2 v3 v4 hp

private theorem clause1088 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause1087 P h v0 v1 v3 hp v4
  · exact clause10 P h v2 v3 hp

private theorem clause1089 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1088 P h hp v0 v1 v2 v3
  · exact clause1070 P h hp

private theorem clause1090 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = true) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1089 P h v0 hp v1 v2

private theorem clause1091 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.lt 10 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 1 2
  · exact clause92 P h v0 v2 hp v1 v6 v5
  · exact clause110 P h v3 v6 v0 v4 hp

private theorem clause1092 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.lt 10 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1091 P h v0 v1 v2 v3 v4 hp v5
  · exact clause299 P h v2 hp

private theorem clause1093 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.lt 10 0 2 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause1092 P h v0 hp v2 v3 v4 v5
  · exact clause5 P h v1 hp v2

private theorem clause1094 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  rcases P.sgn_val 1 9 (by decide) with hp | hp
  · exact clause111 P h v4 v5 v1 hp v0
  · exact clause1093 P h v1 v2 v3 v4 hp v5

private theorem clause1095 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1094 P h v0 v1 v2 hp v3 v4
  · exact clause1090 P h v1 hp v3

private theorem clause1096 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1095 P h hp v0 v1 v2 v3
  · exact clause1070 P h hp

private theorem clause1097 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1096 P h v0 hp v1 v2

private theorem clause1098 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause108 P h v2 v4 hp v3 v0 v1
  · exact clause109 P h v2 v4 hp v3 v0

private theorem clause1099 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 2 3
  · exact clause1098 P h v0 hp v1 v3 v4
  · exact clause95 P h hp v2 v3

private theorem clause1100 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause1099 P h v0 v1 v2 v3 hp
  · exact clause107 P h v1 hp v3 v0

private theorem clause1101 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1100 P h v0 v2 hp v3
  · exact clause299 P h v1 hp

private theorem clause1102 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause1097 P h v0 v2 hp
  · exact clause1101 P h v0 v1 v2 hp

private theorem clause1103 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1102 P h v0 hp v1
  · exact clause1090 P h v0 hp v1

private theorem clause1104 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1103 P h hp v4
  · exact clause65 P h v0 v2 v1 hp v3 v4

private theorem clause1105 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1104 P h v0 v1 v2 v3 hp
  · exact clause1079 P h v0 v1 v3 hp

private theorem clause1106 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1105 P h hp v2 v3 v5
  · exact clause59 P h v0 hp v1 v2 v4 v5

private theorem clause1107 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause906 P h v0 v1 hp
  · exact clause1106 P h v0 v1 v2 v3 hp v4

private theorem clause1108 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1107 P h v0 v1 v2 hp v3
  · exact clause1070 P h hp

private theorem clause1109 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause108 P h v2 v4 hp v3 v0 v1
  · exact clause109 P h v2 v4 hp v3 v0

private theorem clause1110 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 2 3
  · exact clause1109 P h v0 hp v1 v3 v4
  · exact clause95 P h hp v2 v3

private theorem clause1111 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause1110 P h v0 v1 v2 v3 hp
  · exact clause107 P h v1 hp v3 v0

private theorem clause1112 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1111 P h v0 v2 hp v3
  · exact clause299 P h v1 hp

private theorem clause1113 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause1097 P h v0 v2 hp
  · exact clause1112 P h v0 v1 v2 hp

private theorem clause1114 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1113 P h v0 hp v1
  · exact clause1090 P h v0 hp v1

private theorem clause1115 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1114 P h hp v4
  · exact clause71 P h v0 v2 v1 hp v3 v4

private theorem clause1116 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 0 8 = -1) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1115 P h v0 v1 hp v2 v3
  · exact clause1070 P h hp

private theorem clause1117 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause75 P h v0 v2 v1 v3 v4 hp
  · exact clause10 P h v2 v3 hp

private theorem clause1118 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1074 P h v1 hp v3
  · exact clause1117 P h v0 v1 v2 hp v3

private theorem clause1119 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause70 P h v0 v2 v1 hp v4 v5
  · exact clause1118 P h v2 hp v3 v5

private theorem clause1120 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1116 P h v0 v1 v4 hp
  · exact clause1119 P h v0 v1 v2 v3 v4 hp

private theorem clause1121 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause55 P h v0 hp v1 v2 v5 v6
  · exact clause1120 P h hp v2 v3 v4 v6

private theorem clause1122 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1108 P h v0 v1 v2 hp
  · exact clause1121 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1123 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause906 P h v0 v1 hp
  · exact clause1122 P h v0 v1 v2 v3 v4 hp

private theorem clause1124 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 10 0 1 = true) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1123 P h v0 v1 v2 hp v3
  · exact clause1070 P h hp

private theorem clause1125 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1124 P h v0 v1 v2 hp

private theorem clause1126 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause54 P h v0 hp v1 v2 v5 v6
  · exact clause68 P h hp v3 v2 v4 v6 v7

private theorem clause1127 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.lt 10 0 1 = true) (v6 : P.lt 10 0 2 = true) (v7 : P.sgn 0 10 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1126 P h v0 v1 v2 v3 v4 v8 hp v9
  · exact clause187 P h v0 v1 v2 v5 v6 v7 v8 hp v9

private theorem clause1128 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1127 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8
  · exact clause75 P h v3 v4 hp v5 v8 v6

private theorem clause1129 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause1128 P h v0 v1 v2 v3 v4 v5 hp v6 v7
  · exact clause10 P h v4 v5 hp

private theorem clause1130 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1129 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause1125 P h v0 v1 hp

private theorem clause1131 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.lt 10 0 2 = true) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause906 P h v0 v1 hp
  · exact clause1130 P h v0 v1 v2 v3 v4 hp v5

private theorem clause1132 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1131 P h v0 v1 hp v2 v3 v4
  · exact clause1070 P h hp

private theorem clause1133 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 10 0 2 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1132 P h v0 v1 hp v2 v3

private theorem clause1134 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause68 P h v0 v2 v1 hp v4 v5
  · exact clause1074 P h hp v3 v5

private theorem clause1135 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause54 P h v0 hp v1 v2 v5 v6
  · exact clause1134 P h hp v2 v3 v4 v6 v7

private theorem clause1136 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1135 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause1133 P h v0 v1 hp v6

private theorem clause1137 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1136 P h v0 v1 hp v2 v3 v4 v5
  · exact clause1108 P h v0 v1 hp v4

private theorem clause1138 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause906 P h v0 v1 hp
  · exact clause1137 P h v0 v1 v2 hp v3 v4

private theorem clause1139 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1138 P h v0 v1 hp v2 v3
  · exact clause1070 P h hp

private theorem clause1140 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) (v8 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause283 P h hp v2 v3 v4 v5 v7 v8
  · exact clause58 P h v0 hp v1 v2 v6 v7

private theorem clause1141 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.lt 10 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1139 P h v0 v1 hp v7
  · exact clause1140 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause1142 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 10 0 1 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1141 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause1133 P h v0 v1 hp v6

private theorem clause1143 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1142 P h v0 v1 hp v2 v3 v4 v5
  · exact clause1125 P h v0 v1 hp

private theorem clause1144 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause906 P h v0 v1 hp
  · exact clause1143 P h v0 v1 v2 v3 hp v4

private theorem clause1145 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1144 P h v0 v1 hp v2 v3
  · exact clause1070 P h hp

private theorem clause1146 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1145 P h v0 v1 hp v2

private theorem clause1147 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) (v4 : P.sgn 3 9 = 1) : False := by
  cases hp : P.lt 9 0 3
  · exact clause108 P h v2 v4 hp v3 v0 v1
  · exact clause109 P h v2 v4 hp v3 v0

private theorem clause1148 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 9 2 3 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  rcases P.sgn_val 3 9 (by decide) with hp | hp
  · exact clause1147 P h v0 v1 v2 v3 hp
  · exact clause107 P h v2 hp v3 v0

private theorem clause1149 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) (v3 : P.sgn 2 9 = -1) : False := by
  cases hp : P.lt 9 2 3
  · exact clause1148 P h v0 hp v1 v3
  · exact clause95 P h hp v2 v3

private theorem clause1150 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 2 9 (by decide) with hp | hp
  · exact clause1097 P h v0 v1 hp
  · exact clause1149 P h v0 v1 v2 hp

private theorem clause1151 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause63 P h hp v3 v2 v4 v6 v7
  · exact clause58 P h v0 hp v1 v2 v5 v6

private theorem clause1152 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1151 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause1146 P h v0 v1 hp

private theorem clause1153 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1152 P h v0 v1 hp v2 v3 v4 v5
  · exact clause1125 P h v0 v1 hp

private theorem clause1154 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause906 P h v0 v1 hp
  · exact clause1153 P h v0 v1 v2 v3 hp v4

private theorem clause1155 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1154 P h v0 v1 hp v2 v3
  · exact clause1070 P h hp

private theorem clause1156 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause54 P h v0 hp v1 v2 v5 v6
  · exact clause69 P h hp v3 v2 v4 v6 v7

private theorem clause1157 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1156 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause1155 P h v0 v1 v4 hp

private theorem clause1158 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1157 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause1146 P h v0 v1 hp

private theorem clause1159 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1158 P h v0 v1 hp v2 v3 v4
  · exact clause1125 P h v0 v1 hp

private theorem clause1160 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause906 P h v0 v1 hp
  · exact clause1159 P h v0 v1 v2 v3 hp

private theorem clause1161 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 2 = true) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1160 P h v0 v1 hp v2
  · exact clause1070 P h hp

private theorem clause1162 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1150 P h v0 v2 hp
  · exact clause299 P h v1 hp

private theorem clause1163 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1162 P h v0 hp v1
  · exact clause1090 P h v0 hp v1

private theorem clause1164 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1163 P h hp v2
  · exact clause1161 P h v0 v1 hp

private theorem clause1165 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = false) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1164 P h v0 v1 hp
  · exact clause1146 P h v0 v1 hp

private theorem clause1166 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1150 P h v0 v2 hp
  · exact clause299 P h v1 hp

private theorem clause1167 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1166 P h v0 hp v1
  · exact clause1090 P h v0 hp v1

private theorem clause1168 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1038 P h v0 v1 hp v4
  · exact clause504 P h v2 v3 hp v5

private theorem clause1169 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause46 P h v0 v2 v1 v3 hp v4
  · exact clause1168 P h v0 v1 v2 v3 hp v4

private theorem clause1170 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 8 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1169 P h v0 v1 hp v2 v5
  · exact clause69 P h hp v3 v2 v4 v5 v6

private theorem clause1171 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1170 P h hp v0 v1 v2 v3 v4 v5
  · exact clause1165 P h hp v0

private theorem clause1172 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1167 P h hp v4
  · exact clause1171 P h v0 v1 v2 hp v3 v4

private theorem clause1173 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1172 P h v0 v1 hp v2 v3
  · exact clause1070 P h hp

private theorem clause1174 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1038 P h v0 v1 hp v2
  · exact clause849 P h v0 v1 hp v2

private theorem clause1175 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1174 P h hp v0 v1
  · exact clause1165 P h hp v0

private theorem clause1176 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause63 P h hp v3 v2 v4 v6 v7
  · exact clause50 P h v0 hp v1 v2 v5 v6

private theorem clause1177 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1173 P h v1 v2 hp v6
  · exact clause1176 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause1178 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1177 P h v0 v1 v2 v3 v4 hp v5
  · exact clause1175 P h v1 hp

private theorem clause1179 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1178 P h hp v0 v1 v2 v3 v4
  · exact clause1165 P h hp v0

private theorem clause1180 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1167 P h hp v3
  · exact clause1179 P h v0 v1 v2 hp v3

private theorem clause1181 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1180 P h v0 v1 hp v2
  · exact clause1070 P h hp

private theorem clause1182 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = -1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause47 P h v0 hp v1 v2 v5 v6
  · exact clause71 P h hp v3 v2 v4 v6 v7

private theorem clause1183 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1181 P h v1 hp v6
  · exact clause1182 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause1184 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1183 P h v0 v1 v2 v3 hp v4 v5
  · exact clause1175 P h v1 hp

private theorem clause1185 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1184 P h hp v0 v1 v2 v3 v4
  · exact clause1165 P h hp v0

private theorem clause1186 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.sgn 0 8 = -1) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1167 P h hp v3
  · exact clause1185 P h v0 v1 hp v2 v3

private theorem clause1187 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 8 = -1) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1186 P h v0 hp v1 v2
  · exact clause1070 P h hp

private theorem clause1188 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 8 = 1) (v7 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause65 P h hp v3 v2 v4 v6 v7
  · exact clause51 P h v0 hp v1 v2 v5 v6

private theorem clause1189 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1188 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause1187 P h v1 hp v6

private theorem clause1190 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1181 P h v1 hp v5
  · exact clause1189 P h v0 v1 hp v2 v3 v4 v5

private theorem clause1191 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1190 P h v0 v1 v2 v3 hp v4
  · exact clause1175 P h v1 hp

private theorem clause1192 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1191 P h hp v0 v1 v2 v3
  · exact clause1165 P h hp v0

private theorem clause1193 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1167 P h hp v2
  · exact clause1192 P h v0 v1 hp v2

private theorem clause1194 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1193 P h v0 hp v1
  · exact clause1070 P h hp

private theorem clause1195 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause75 P h v0 v2 v1 v3 v4 hp
  · exact clause10 P h v2 v3 hp

private theorem clause1196 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause1074 P h v1 hp v3
  · exact clause1195 P h v0 v1 v2 hp v3

private theorem clause1197 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1196 P h hp v0 v1 v2
  · exact clause1070 P h hp

private theorem clause1198 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause297 P h hp
  · exact clause1197 P h v0 hp v1

private theorem clause1199 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause70 P h v0 v2 v1 hp v3 v4
  · exact clause1198 P h hp v4

private theorem clause1200 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause51 P h v0 v2 v1 v3 v5 hp
  · exact clause1199 P h v2 v3 v4 hp v6

private theorem clause1201 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1194 P h v1 hp
  · exact clause1200 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1202 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1201 P h v0 v1 v2 v3 v4 hp
  · exact clause1175 P h v1 hp

private theorem clause1203 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1202 P h hp v0 v1 v2 v3
  · exact clause1125 P h hp v0 v2

private theorem clause1204 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1203 P h v0 v1 v2 hp
  · exact clause1070 P h hp

private theorem clause1205 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause68 P h v2 v4 v3 v5 hp v7
  · exact clause50 P h v0 v2 v1 v3 v6 hp

private theorem clause1206 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 0 1 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1205 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause1198 P h hp v6

private theorem clause1207 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1206 P h v0 v1 v2 hp v3 v4 v5
  · exact clause1204 P h v1 v2 hp

private theorem clause1208 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1194 P h v1 hp
  · exact clause1207 P h v0 v1 v2 v3 v4 hp

private theorem clause1209 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 9 0 1 = false) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1208 P h v0 v1 v2 v3 hp
  · exact clause1175 P h v1 hp

private theorem clause1210 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 9 0 1 = false) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1209 P h hp v0 v1 v2
  · exact clause1165 P h hp v0

private theorem clause1211 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 1 = true) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1210 P h v0 v1 hp
  · exact clause1070 P h hp

private theorem clause1212 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause46 P h v0 v2 v1 v3 v6 hp
  · exact clause62 P h v2 v4 v3 v5 hp v7

private theorem clause1213 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 0 1 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1212 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause1198 P h hp v6

private theorem clause1214 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1213 P h v0 v1 hp v2 v3 v4 v5
  · exact clause1211 P h v1 hp

private theorem clause1215 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1194 P h v1 hp
  · exact clause1214 P h v0 v1 v2 v3 v4 hp

private theorem clause1216 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1215 P h v0 v1 v2 v3 hp
  · exact clause1175 P h v1 hp

private theorem clause1217 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1216 P h hp v0 v1 v2
  · exact clause1165 P h hp v0

private theorem clause1218 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1217 P h v0 v1 hp
  · exact clause1070 P h hp

private theorem clause1219 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1079 P h v2 v3 hp v5
  · exact clause47 P h v0 v2 v1 v3 v4 hp

private theorem clause1220 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1218 P h v1 hp
  · exact clause1219 P h v0 v1 v2 hp v3 v4

private theorem clause1221 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1220 P h v0 v1 hp v2 v3
  · exact clause1211 P h v1 hp

private theorem clause1222 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1194 P h v1 hp
  · exact clause1221 P h v0 v1 v2 hp

private theorem clause1223 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1222 P h v0 v1 hp
  · exact clause1175 P h v1 hp

private theorem clause1224 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1223 P h hp v0
  · exact clause1165 P h hp v0

private theorem clause1225 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause447 P h v0 v1 hp v2
  · exact clause939 P h v0 v1 hp v2

private theorem clause1226 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1225 P h v0 hp v1

private theorem clause1227 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1079 P h v2 v3 hp v5
  · exact clause49 P h v0 v2 v1 v3 v4 hp

private theorem clause1228 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1226 P h v0 hp
  · exact clause1227 P h v0 v1 v2 v3 hp v4

private theorem clause1229 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1228 P h v0 hp v1 v2 v3

private theorem clause1230 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause469 P h v0 v1 v2 hp
  · exact clause62 P h v1 v3 v2 v4 hp v5

private theorem clause1231 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1230 P h v0 v1 v2 v3 hp v4
  · exact clause1198 P h hp v4

private theorem clause1232 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1231 P h hp v0 v1 v2 v3

private theorem clause1233 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1232 P h v0 v1 hp v2
  · exact clause1070 P h hp

private theorem clause1234 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause172 P h v0 hp v1
  · exact clause390 P h v0 hp

private theorem clause1235 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1056 P h v1 v2 hp v3
  · exact clause1234 P h v0 hp

private theorem clause1236 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause1235 P h hp v0 v1 v2
  · exact clause374 P h hp v0 v1 v2

private theorem clause1237 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause57 P h v0 v2 v1 v3 hp v4
  · exact clause1236 P h v0 v1 hp

private theorem clause1238 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1229 P h hp v1 v2 v4
  · exact clause1237 P h hp v0 v1 v2 v3

private theorem clause1239 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause64 P h v1 v3 v2 v4 hp v5
  · exact clause1238 P h v0 v1 v2 hp v5

private theorem clause1240 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1233 P h v1 hp v4
  · exact clause1239 P h v0 v1 hp v2 v3 v4

private theorem clause1241 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1240 P h v0 v1 v2 hp v3
  · exact clause1198 P h hp v3

private theorem clause1242 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1241 P h hp v0 v1 v2

private theorem clause1243 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1242 P h v0 hp v1
  · exact clause1070 P h hp

private theorem clause1244 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause172 P h v0 hp v1
  · exact clause390 P h v0 hp

private theorem clause1245 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1056 P h v1 v2 hp v3
  · exact clause1244 P h v0 hp

private theorem clause1246 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause1245 P h hp v0 v1 v2
  · exact clause374 P h hp v0 v1 v2

private theorem clause1247 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause61 P h v0 v2 v1 v3 hp v4
  · exact clause1246 P h v0 v1 hp

private theorem clause1248 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1247 P h v0 hp v1 v2 v3

private theorem clause1249 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1226 P h v0 hp
  · exact clause53 P h v0 v2 v1 v3 hp v4

private theorem clause1250 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1249 P h hp v0 v1 v2 v3
  · exact clause1248 P h hp v1 v2 v3

private theorem clause1251 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1250 P h v0 v1 v2 hp
  · exact clause70 P h v1 v3 v2 v4 hp v5

private theorem clause1252 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1243 P h hp v4
  · exact clause1251 P h v0 hp v1 v2 v3 v4

private theorem clause1253 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1252 P h v0 v1 v2 hp v3
  · exact clause1198 P h hp v3

private theorem clause1254 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1253 P h hp v0 v1 v2

private theorem clause1255 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1254 P h v0 hp v1
  · exact clause1070 P h hp

private theorem clause1256 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1226 P h v0 hp
  · exact clause52 P h v0 v2 v1 v3 hp v4

private theorem clause1257 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1256 P h v0 hp v1 v2 v3

private theorem clause1258 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause172 P h v0 hp v1
  · exact clause390 P h v0 hp

private theorem clause1259 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1056 P h v1 v2 hp v3
  · exact clause1258 P h v0 hp

private theorem clause1260 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause1259 P h hp v0 v1 v2
  · exact clause374 P h hp v0 v1 v2

private theorem clause1261 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause60 P h v0 v2 v1 v3 hp v4
  · exact clause1260 P h v0 v1 hp

private theorem clause1262 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1257 P h hp v1 v2 v3
  · exact clause1261 P h hp v0 v1 v2 v3

private theorem clause1263 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 9 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause68 P h v1 v3 v2 v4 hp v5
  · exact clause1262 P h v0 v1 v2 hp

private theorem clause1264 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1263 P h v0 v1 hp v2 v3 v4
  · exact clause1255 P h hp v4

private theorem clause1265 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1243 P h hp v3
  · exact clause1264 P h v0 hp v1 v2 v3

private theorem clause1266 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1265 P h v0 v1 hp v2
  · exact clause1198 P h hp v2

private theorem clause1267 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1266 P h hp v0 v1

private theorem clause1268 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1267 P h hp v0
  · exact clause1070 P h hp

private theorem clause1269 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause172 P h v0 hp v1
  · exact clause390 P h v0 hp

private theorem clause1270 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1056 P h v1 v2 hp v3
  · exact clause1269 P h v0 hp

private theorem clause1271 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause1270 P h hp v0 v1 v2
  · exact clause374 P h hp v0 v1 v2

private theorem clause1272 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause60 P h v0 v2 v1 v3 hp v4
  · exact clause1271 P h v0 v1 hp

private theorem clause1273 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1257 P h hp v1 v2 v3
  · exact clause1272 P h hp v0 v1 v2 v3

private theorem clause1274 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause69 P h v1 v3 v2 v4 hp v5
  · exact clause1273 P h v0 v1 v2 hp

private theorem clause1275 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1167 P h hp v4
  · exact clause1274 P h v0 v1 v2 v3 hp v4

private theorem clause1276 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1275 P h v0 v1 v2 v3 hp
  · exact clause1268 P h hp

private theorem clause1277 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 9 0 1 = false) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1276 P h hp v0 v1 v2

private theorem clause1278 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = false) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1277 P h v0 v1 hp
  · exact clause1070 P h hp

private theorem clause1279 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 8 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1226 P h v0 hp
  · exact clause53 P h v0 v2 v1 v3 hp v4

private theorem clause1280 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1279 P h hp v0 v1 v2 v3
  · exact clause1248 P h hp v1 v2 v3

private theorem clause1281 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause1280 P h v0 v1 v2 hp
  · exact clause1116 P h v1 v2 hp v3

private theorem clause1282 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1278 P h v1 hp
  · exact clause1281 P h v0 v1 hp v2

private theorem clause1283 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1282 P h v0 v1 hp
  · exact clause1268 P h hp

private theorem clause1284 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1283 P h hp v0

private theorem clause1285 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause65 P h v2 v4 v3 v5 hp v7
  · exact clause49 P h v0 v2 v1 v3 v6 hp

private theorem clause1286 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1167 P h hp v6
  · exact clause1285 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause1287 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1226 P h v0 hp
  · exact clause1286 P h v0 v1 v2 v3 v4 hp v5

private theorem clause1288 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1287 P h v0 v1 hp v2 v3 v4
  · exact clause1284 P h hp

private theorem clause1289 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1288 P h v0 v1 v2 v3 hp
  · exact clause1268 P h hp

private theorem clause1290 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1289 P h v0 hp v1 v2

private theorem clause1291 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 2 = true) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1290 P h v0 v1 hp
  · exact clause1070 P h hp

private theorem clause1292 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause172 P h v0 hp v1
  · exact clause390 P h v0 hp

private theorem clause1293 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1056 P h v1 v2 hp v3
  · exact clause1292 P h v0 hp

private theorem clause1294 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause1293 P h hp v0 v1 v2
  · exact clause374 P h hp v0 v1 v2

private theorem clause1295 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 8 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause57 P h v0 v2 v1 v3 hp v4
  · exact clause1294 P h v0 v1 hp

private theorem clause1296 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause65 P h v2 v4 v3 v5 hp v6
  · exact clause1295 P h v0 v1 v2 v3 hp

private theorem clause1297 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 0 1 = false) (v5 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1167 P h hp v5
  · exact clause1296 P h v0 v1 v2 v3 v4 hp v5

private theorem clause1298 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause1291 P h hp v2
  · exact clause1297 P h hp v0 v1 v2 v3 v4

private theorem clause1299 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1298 P h v0 hp v1 v2 v3
  · exact clause1284 P h hp

private theorem clause1300 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 9 0 1 = false) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1299 P h v0 v1 v2 hp
  · exact clause1268 P h hp

private theorem clause1301 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 1 = false) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1300 P h hp v0 v1

private theorem clause1302 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) : False := by
  cases hp : P.lt 9 0 1
  · exact clause1301 P h v0 hp
  · exact clause1070 P h hp

private theorem clause1303 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 9 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause469 P h v0 v1 v2 hp
  · exact clause63 P h v1 v3 v2 v4 hp v5

private theorem clause1304 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 9 0 2
  · exact clause1167 P h hp v4
  · exact clause1303 P h v0 v1 v2 v3 hp v4

private theorem clause1305 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 9 0 1 = false) (v3 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1304 P h v0 v1 hp v2 v3
  · exact clause1302 P h hp

private theorem clause1306 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.sgn 0 9 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause1305 P h v0 hp v1 v2
  · exact clause1284 P h hp

private theorem clause1307 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 1 = false) : False := by
  rcases P.sgn_val 0 9 (by decide) with hp | hp
  · exact clause1306 P h v0 v1 hp
  · exact clause1268 P h hp

private theorem clause1308 (P : Pattern tenVertex11) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1224 P h hp
  · exact clause1307 P h hp v0

private theorem clause1309 (P : Pattern tenVertex11) (h : Satisfies P)  : False := by
  cases hp : P.lt 9 0 1
  · exact clause1308 P h hp
  · exact clause1070 P h hp

theorem ten_vertex_case_11 (P : Pattern tenVertex11) : ¬ Satisfies P := by
  intro h
  exact clause1309 P h
theorem ten_vertex_entry_11 : (instances 10)[11]? =
    some ("dumbbell_3_7_1_rot1", tenVertex11) := rfl

end Thrackle

#print axioms Thrackle.ten_vertex_case_11
#print axioms Thrackle.ten_vertex_entry_11
