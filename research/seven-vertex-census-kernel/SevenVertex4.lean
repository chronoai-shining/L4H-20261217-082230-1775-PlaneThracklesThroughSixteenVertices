import SevenVertexSupport

namespace Thrackle

def sevenVertex4 : Inst := ⟨7, #[(0, 1), (0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 6), (6, 1)], [(0, [0, 1, 3]), (1, [0, 2, 7])]⟩

open SevenVertexSupport

private noncomputable def chosenColours (P : Pattern sevenVertex4) (h : Satisfies P)
    (u a b r : Nat) (ht : IsTriangle sevenVertex4 u a b r) : Colouring :=
  Classical.choose (h.t u a b r ht)

private theorem chosenColours_spec (P : Pattern sevenVertex4) (h : Satisfies P)
    (u a b r : Nat) (ht : IsTriangle sevenVertex4 u a b r) (e : Nat) (p q : Pt)
    (he : e < sevenVertex4.m) (ha : e ≠ a) (hb : e ≠ b) (hr : e ≠ r)
    (hp : isPt sevenVertex4 u a b r e p = true) (hq : isPt sevenVertex4 u a b r e q = true)
    (hlt : ptLt P e p q = true) :
    ((chosenColours P h u a b r ht).at sevenVertex4 e p !=
      (chosenColours P h u a b r ht).at sevenVertex4 e q) =
      (sideCounts P u a b r e p q a !=
      (sideCounts P u a b r e p q b != sideCounts P u a b r e p q r)) :=
  Classical.choose_spec (h.t u a b r ht) e p q he ha hb hr hp hq hlt

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 5 6 = true) (v2 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 4 5 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 5 6 = false) (v2 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 6 5 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 5 = false) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 1 4 7 = true) : False := by
  have rev0 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 7 5 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 5 6 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 5 7 = false) : False := by
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 5 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 3 6 = false) : False := by
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 3 4 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 3 6 = true) : False := by
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 6 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 3 6 = true) : False := by
  have rev0 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 6 5 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 5 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 2 6 = false) : False := by
  have rev0 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 2 5 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause8 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 3 2 7 = false) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 2 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause9 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 3 2 7 = true) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 6 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause10 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 3 5 7 = false) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 5 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause11 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause12 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause13 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 7 = true) (v2 : P.lt 4 0 7 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause14 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 4 0 6 = true) : False := by
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 6 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause15 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 4 0 7 = true) : False := by
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 7 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause16 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 4 0 7 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause17 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 4 1 6 = true) : False := by
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 6 2 1 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause18 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 4 1 7 = true) : False := by
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 7 2 1 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause19 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 7 = true) (v2 : P.lt 5 0 7 = false) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 2 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause20 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 7 = false) (v2 : P.lt 5 0 7 = true) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 7 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause21 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 5 0 7 = false) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 3 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause22 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 5 0 7 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 7 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause23 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 5 2 7 = false) : False := by
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 2 3 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause24 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause25 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause26 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 3 = true) (v2 : P.lt 6 0 3 = false) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 0 1 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause27 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 4 = true) (v2 : P.lt 6 0 4 = false) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 0 1 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause28 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 6 0 3 = true) : False := by
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause29 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 6 0 4 = false) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 0 3 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause30 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 6 2 4 = false) : False := by
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 2 3 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause31 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 1 4 = true) : False := by
  have rev0 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 4 3 1 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause32 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.lt 7 1 5 = false) : False := by
  have rev0 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 1 4 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause33 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.lt 7 3 5 = false) : False := by
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 4 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause34 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause35 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause36 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause37 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.lt 0 4 5 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause38 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause39 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause40 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause41 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.lt 0 4 5 = false) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause42 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have rev7 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause43 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause44 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have rev7 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause45 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.lt 0 4 5 = false) (v7 : P.sgn 0 6 = -1) (v8 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 0 6 (by decide)
  have rev8 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause46 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.lt 0 4 5 = true) (v7 : P.sgn 0 6 = -1) (v8 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 0 6 (by decide)
  have rev8 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause47 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.lt 0 4 5 = false) (v7 : P.sgn 0 6 = 1) (v8 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 0 6 (by decide)
  have rev8 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause48 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.lt 0 4 5 = true) (v7 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause49 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.lt 0 4 5 = true) (v7 : P.sgn 0 6 = 1) (v8 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 0 6 (by decide)
  have rev8 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause50 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause51 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause52 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause53 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause54 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 4 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause55 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 4 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause56 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause57 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause58 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause59 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause60 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.lt 0 4 5 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.lt 0 5 6 = true) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause61 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.lt 0 4 5 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause62 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.lt 0 4 5 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.lt 0 5 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause63 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause64 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.lt 0 5 6 = true) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause65 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause66 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.lt 0 5 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause67 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.lt 0 4 5 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.lt 0 4 6 = false) (v7 : P.lt 0 5 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 0 5 (by decide)
  have rev4 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause68 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.lt 0 4 5 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 0 5 (by decide)
  have rev4 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause69 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.lt 0 4 5 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 0 5 (by decide)
  have rev4 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause70 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.lt 0 4 5 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have rev7 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause71 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.lt 0 4 5 = true) (v6 : P.sgn 0 6 = -1) (v7 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have rev7 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause72 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.lt 0 4 5 = false) (v6 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause73 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.lt 0 4 5 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have rev7 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause74 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.lt 0 4 5 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have rev7 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause75 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause76 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.lt 0 4 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause77 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.lt 0 5 6 = false) : False := by
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause78 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 5 6 = false) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause79 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = -1) (v3 : P.lt 0 5 6 = true) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause80 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 5 6 = false) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause81 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 5 6 = true) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause82 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = -1) (v3 : P.lt 0 5 6 = false) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause83 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = -1) (v3 : P.lt 0 5 6 = true) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause84 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 5 6 = true) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause85 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) : False := by
  have rev0 := P.sgn_anti 1 7 (by decide)
  have equation := h.k1 1 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0] at equation

private theorem clause86 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 1 4 = -1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 4 (by decide)
  have equation := k2Parity P 1 1 3 0 2 3 4 <|
    h.k2 1 (by decide) 1 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause87 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 1 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have equation := k2Parity P 1 1 6 0 2 6 7 <|
    h.k2 1 (by decide) 1 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause88 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 1 3 = true) (v2 : P.lt 7 1 4 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 1 4 = -1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have equation := k2Parity P 1 1 3 0 7 3 4 <|
    h.k2 1 (by decide) 1 3 0 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause89 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 7 1 3 = true) (v2 : P.lt 7 1 4 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 1 4 = 1) (v5 : P.lt 1 4 7 = true) : False := by
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 1 1 3 2 7 3 4 <|
    h.k2 1 (by decide) 1 3 2 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause90 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 7 1 5 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 1 6 7 = false) : False := by
  have rev0 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.sgn_anti 1 5 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 1 1 5 2 7 5 6 <|
    h.k2 1 (by decide) 1 5 2 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause91 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 1 3 = false) (v1 : P.sgn 1 4 = 1) (v2 : P.sgn 1 5 = -1) : False := by
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have equation := k2Parity P 1 3 4 3 4 4 5 <|
    h.k2 1 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause92 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 1 3 = true) (v1 : P.lt 7 1 3 = false) (v2 : P.lt 4 1 6 = false) (v3 : P.lt 6 1 4 = false) (v4 : P.lt 4 1 7 = false) (v5 : P.lt 7 1 4 = false) (v6 : P.sgn 1 4 = 1) (v7 : P.sgn 1 6 = 1) (v8 : P.sgn 1 7 = -1) : False := by
  have rev0 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 4 1 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 4 (by decide)
  have rev7 := P.sgn_anti 1 6 (by decide)
  have rev8 := P.sgn_anti 1 7 (by decide)
  have equation := k2Parity P 1 3 6 3 4 6 7 <|
    h.k2 1 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, rev8, v8] at equation

private theorem clause93 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 1 3 = true) (v1 : P.lt 7 1 3 = false) (v2 : P.lt 4 1 6 = true) (v3 : P.lt 4 1 7 = false) (v4 : P.lt 7 1 4 = false) (v5 : P.sgn 1 4 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False := by
  have rev0 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 1 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 4 (by decide)
  have rev6 := P.sgn_anti 1 6 (by decide)
  have rev7 := P.sgn_anti 1 7 (by decide)
  have equation := k2Parity P 1 3 6 3 4 6 7 <|
    h.k2 1 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7] at equation

private theorem clause94 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 2 3 = 1) : False := by
  have rev0 := P.sgn_anti 2 3 (by decide)
  have equation := h.k1 2 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0] at equation

private theorem clause95 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause96 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.sgn 2 6 = -1) : False := by
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have equation := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause97 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.sgn 2 6 = -1) : False := by
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have equation := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause98 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 2 3 4 = true) : False := by
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 0 3 0 3 3 4 <|
    h.k2 2 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause99 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 3 2 5 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.lt 2 3 6 = true) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 3 (by decide)
  have rev7 := P.sgn_anti 2 5 (by decide)
  have rev8 := P.sgn_anti 2 6 (by decide)
  have rev9 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 0 5 0 3 5 6 <|
    h.k2 2 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, rev8, v8, ← rev9, v9] at equation

private theorem clause100 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 3 2 7 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 2 3 6 = false) : False := by
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 3 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 0 6 0 3 6 7 <|
    h.k2 2 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause101 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 2 3 6 = false) : False := by
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 0 6 0 3 6 7 <|
    h.k2 2 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause102 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.lt 3 2 7 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 3 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := k2Parity P 2 0 6 0 3 6 7 <|
    h.k2 2 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause103 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 2 3 4 = false) : False := by
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 0 3 1 3 3 4 <|
    h.k2 2 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause104 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 3 2 5 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.lt 2 3 5 = false) (v9 : P.sgn 2 6 = -1) (v10 : P.lt 2 3 6 = true) : False := by
  have rev0 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 3 (by decide)
  have rev7 := P.sgn_anti 2 5 (by decide)
  have rev8 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 2 6 (by decide)
  have rev10 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 0 5 1 3 5 6 <|
    h.k2 2 (by decide) 0 5 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9, ← rev10, v10] at equation

private theorem clause105 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 3 2 7 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 4 2 7 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.lt 2 3 4 = false) (v8 : P.sgn 2 6 = 1) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 3 (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 2 6 (by decide)
  have equation := k2Parity P 2 3 6 3 4 6 7 <|
    h.k2 2 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8] at equation

private theorem clause106 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 4 2 7 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.lt 2 3 4 = false) (v9 : P.sgn 2 6 = 1) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 3 (by decide)
  have rev7 := P.sgn_anti 2 4 (by decide)
  have rev8 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 2 6 (by decide)
  have equation := k2Parity P 2 3 6 3 4 6 7 <|
    h.k2 2 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9] at equation

private theorem clause107 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 2 7 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.lt 2 3 4 = false) (v8 : P.sgn 2 6 = 1) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 3 (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 2 6 (by decide)
  have equation := k2Parity P 2 3 6 3 4 6 7 <|
    h.k2 2 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8] at equation

private theorem clause108 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 2 4 5 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 2 5 6 = true) : False := by
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 4 5 4 5 5 6 <|
    h.k2 2 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause109 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 2 7 = true) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 2 6 = -1) (v3 : P.lt 2 5 6 = true) : False := by
  have rev0 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause110 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 2 7 = true) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 2 6 = -1) (v3 : P.lt 2 5 6 = false) : False := by
  have rev0 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause111 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 2 7 = true) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 2 6 = -1) (v3 : P.lt 2 5 6 = true) : False := by
  have rev0 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause112 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 3 7 = 1) (v1 : P.sgn 2 3 = -1) (v2 : P.lt 3 2 7 = false) : False := by
  have rev0 := P.sgn_anti 3 7 (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := h.k1 3 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause113 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := k2Parity P 3 1 4 0 2 4 5 <|
    h.k2 3 (by decide) 1 4 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause114 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.lt 3 2 7 = false) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 6 0 2 6 7 <|
    h.k2 3 (by decide) 1 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause115 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 6 2 3 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.lt 3 2 7 = false) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 6 0 2 6 7 <|
    h.k2 3 (by decide) 1 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause116 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 3 = false) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 2 3 = -1) (v3 : P.lt 3 2 7 = true) : False := by
  have rev0 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 2 0 7 1 2 <|
    h.k2 3 (by decide) 1 2 0 7 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause117 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 3 = false) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 2 3 = -1) : False := by
  have rev0 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have equation := k2Parity P 3 1 2 0 7 1 2 <|
    h.k2 3 (by decide) 1 2 0 7 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause118 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause119 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause120 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause121 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause122 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause123 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have equation := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause124 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.lt 3 6 7 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause125 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := k2Parity P 3 1 6 0 7 6 7 <|
    h.k2 3 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause126 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := k2Parity P 3 1 6 0 7 6 7 <|
    h.k2 3 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause127 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 6 7 = false) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 6 0 7 6 7 <|
    h.k2 3 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause128 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 6 7 = true) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 1 6 0 7 6 7 <|
    h.k2 3 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause129 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 1 3 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := k2Parity P 3 2 4 1 2 4 5 <|
    h.k2 3 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause130 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 1 3 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have equation := k2Parity P 3 2 4 1 2 4 5 <|
    h.k2 3 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause131 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 1 3 = true) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.lt 3 2 5 = false) : False := by
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 2 4 1 2 4 5 <|
    h.k2 3 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause132 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 1 3 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.lt 2 3 6 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.lt 3 2 6 = true) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 3 2 7 = true) : False := by
  have rev0 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 2 6 1 2 6 7 <|
    h.k2 3 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause133 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = false) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause134 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause135 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause136 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = false) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause137 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = true) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause138 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause139 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause140 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause141 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause142 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause143 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 3 5 6 = true) (v7 : P.sgn 3 7 = 1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 7 (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause144 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.lt 3 5 6 = true) (v6 : P.sgn 3 7 = 1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause145 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause146 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 3 5 6 = true) (v7 : P.sgn 3 7 = 1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 7 (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause147 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 3 5 6 = false) (v7 : P.sgn 3 7 = -1) (v8 : P.lt 3 5 7 = false) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 7 (by decide)
  have rev8 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause148 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause149 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.lt 3 5 6 = true) (v6 : P.sgn 3 7 = -1) (v7 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause150 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 5 7 = false) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause151 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 5 7 = false) (v6 : P.lt 3 6 7 = true) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause152 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 6 7 = true) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause153 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.lt 3 5 7 = false) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause154 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 3 5 6 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause155 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 3 5 6 = true) (v5 : P.sgn 3 7 = -1) (v6 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause156 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 3 5 6 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 6 7 = true) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause157 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 3 5 6 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 6 7 = true) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause158 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 1 4 = -1) (v2 : P.lt 4 0 1 = true) : False := by
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have rev2 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have equation := h.k1 4 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause159 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 1 4 = 1) : False := by
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have equation := h.k1 4 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1] at equation

private theorem clause160 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 1 4 = 1) (v2 : P.lt 4 0 1 = false) : False := by
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have rev2 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have equation := h.k1 4 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause161 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.lt 4 2 7 = true) : False := by
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have equation := h.k1 4 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause162 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 4 7 = 1) (v2 : P.lt 4 0 7 = true) (v3 : P.sgn 2 4 = 1) : False := by
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h.k1 4 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause163 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := k2Parity P 4 0 1 0 3 0 2 <|
    h.k2 4 (by decide) 0 1 0 3 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause164 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 4 7 = 1) : False := by
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := k2Parity P 4 0 1 0 3 0 7 <|
    h.k2 4 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause165 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 4 7 = -1) : False := by
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := k2Parity P 4 0 1 0 3 0 7 <|
    h.k2 4 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause166 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 4 0 7 = false) : False := by
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 1 0 3 0 7 <|
    h.k2 4 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause167 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 4 7 = 1) (v5 : P.lt 4 0 7 = false) : False := by
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 1 0 3 2 7 <|
    h.k2 4 (by decide) 0 1 0 3 2 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause168 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 4 0 6 = false) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 5 0 3 5 6 <|
    h.k2 4 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause169 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 6 = 1) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 4 0 5 0 3 5 6 <|
    h.k2 4 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause170 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 4 0 5 0 3 5 6 <|
    h.k2 4 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause171 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 4 0 6 = true) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 5 0 3 5 6 <|
    h.k2 4 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause172 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 6 = 1) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 4 0 5 0 3 5 6 <|
    h.k2 4 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause173 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 6 = 1) (v5 : P.lt 4 0 6 = false) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 5 0 3 5 6 <|
    h.k2 4 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause174 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 6 0 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 4 7 = -1) (v7 : P.lt 4 0 7 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.sgn_anti 4 7 (by decide)
  have rev7 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 6 0 3 6 7 <|
    h.k2 4 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause175 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 6 0 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = 1) (v6 : P.lt 4 0 6 = false) (v7 : P.sgn 4 7 = -1) (v8 : P.lt 4 0 7 = false) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 7 (by decide)
  have rev8 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 6 0 3 6 7 <|
    h.k2 4 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause176 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 6 0 4 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 4 7 = -1) (v7 : P.lt 4 0 7 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.sgn_anti 4 7 (by decide)
  have rev7 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 6 0 3 6 7 <|
    h.k2 4 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause177 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 6 0 4 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = 1) (v6 : P.lt 4 0 6 = true) (v7 : P.sgn 4 7 = -1) (v8 : P.lt 4 0 7 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 7 (by decide)
  have rev8 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 6 0 3 6 7 <|
    h.k2 4 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause178 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 4 7 = -1) (v6 : P.lt 4 0 7 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 6 0 3 6 7 <|
    h.k2 4 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause179 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 6 = 1) (v5 : P.lt 4 0 6 = true) (v6 : P.sgn 4 7 = -1) (v7 : P.lt 4 0 7 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 4 7 (by decide)
  have rev7 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 0 6 0 3 6 7 <|
    h.k2 4 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause180 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.sgn 1 4 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := k2Parity P 4 0 2 1 3 1 2 <|
    h.k2 4 (by decide) 0 2 1 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause181 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 4 = false) (v1 : P.lt 1 4 7 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 1 4 = 1) (v5 : P.lt 4 0 1 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.lt 4 2 7 = true) : False := by
  have rev0 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 2 0 7 1 2 <|
    h.k2 4 (by decide) 1 2 0 7 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause182 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 4 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 1 4 = -1) (v5 : P.lt 4 0 1 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 2 0 7 1 2 <|
    h.k2 4 (by decide) 1 2 0 7 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause183 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 1 4 = 1) (v4 : P.lt 4 0 1 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.lt 4 2 7 = true) : False := by
  have rev0 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have rev4 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 4 (by decide)
  have rev6 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 2 0 7 1 2 <|
    h.k2 4 (by decide) 1 2 0 7 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause184 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.lt 4 0 7 = false) (v6 : P.sgn 4 6 = -1) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 4 1 5 0 7 5 6 <|
    h.k2 4 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause185 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.lt 4 0 7 = true) (v6 : P.sgn 4 6 = 1) (v7 : P.lt 4 0 6 = false) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have rev7 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 5 0 7 5 6 <|
    h.k2 4 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause186 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 0 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = 1) (v7 : P.lt 4 6 7 = true) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have rev7 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 5 0 7 5 6 <|
    h.k2 4 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause187 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.lt 4 0 6 = true) (v5 : P.lt 4 0 7 = false) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.sgn_anti 4 6 (by decide)
  have rev4 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 6 0 7 6 7 <|
    h.k2 4 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause188 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) (v4 : P.lt 4 6 7 = false) (v5 : P.lt 4 0 7 = false) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.sgn_anti 4 6 (by decide)
  have rev4 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 6 0 7 6 7 <|
    h.k2 4 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause189 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 6 0 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.lt 4 0 7 = true) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 4 0 6 = false) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 6 0 7 6 7 <|
    h.k2 4 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause190 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 6 0 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.lt 4 0 7 = true) (v5 : P.sgn 4 6 = 1) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 4 1 6 0 7 6 7 <|
    h.k2 4 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause191 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.lt 4 2 7 = false) (v7 : P.sgn 4 6 = 1) (v8 : P.lt 4 2 6 = true) : False := by
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have rev8 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 5 2 7 5 6 <|
    h.k2 4 (by decide) 1 5 2 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause192 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 4 2 7 = true) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = true) : False := by
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 1 6 2 7 6 7 <|
    h.k2 4 (by decide) 1 6 2 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause193 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.lt 4 2 7 = false) (v5 : P.sgn 4 6 = 1) : False := by
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 4 1 6 2 7 6 7 <|
    h.k2 4 (by decide) 1 6 2 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause194 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 4 6 7 = false) : False := by
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause195 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = 1) : False := by
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause196 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = -1) : False := by
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause197 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 5 7 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 5 2 7 = false) : False := by
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have equation := h.k1 5 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause198 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 5 7 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 0 2 = true) : False := by
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h.k1 5 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause199 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 1 5 7 = false) (v3 : P.lt 7 1 5 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 5 7 = -1) (v7 : P.lt 5 0 7 = true) : False := by
  have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 1 5 (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 0 6 0 1 6 7 <|
    h.k2 5 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause200 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 3 5 = 1) (v4 : P.lt 5 0 3 = true) (v5 : P.sgn 5 7 = -1) : False := by
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 5 0 1 0 3 0 7 <|
    h.k2 5 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause201 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 0 3 = false) (v4 : P.sgn 5 7 = -1) (v5 : P.lt 5 0 7 = false) : False := by
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 0 1 0 3 0 7 <|
    h.k2 5 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause202 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 0 3 = true) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 0 3 0 3 3 4 <|
    h.k2 5 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause203 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 0 3 = true) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 0 3 0 3 3 4 <|
    h.k2 5 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause204 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 5 = true) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 1 3 = false) : False := by
  have rev0 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 0 3 1 3 3 4 <|
    h.k2 5 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause205 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 0 7 = false) : False := by
  have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 1 6 0 7 6 7 <|
    h.k2 5 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause206 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 2 7 = true) : False := by
  have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 1 6 2 7 6 7 <|
    h.k2 5 (by decide) 1 6 2 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause207 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 5 7 = -1) (v6 : P.lt 5 3 7 = true) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause208 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.lt 7 4 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 7 = 1) (v6 : P.lt 5 3 7 = false) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause209 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 6 = -1) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 1 6 = 1) : False := by
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 6 (by decide)
  have equation := h.k1 6 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause210 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 1 6 = 1) (v3 : P.lt 6 1 3 = false) : False := by
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have equation := h.k1 6 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause211 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 2 6 = -1) (v2 : P.lt 6 0 2 = false) : False := by
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h.k1 6 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause212 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 2 6 = 1) : False := by
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have equation := h.k1 6 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1] at equation

private theorem clause213 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 2 6 = 1) (v2 : P.lt 6 0 2 = true) : False := by
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h.k1 6 (by decide) 1 0 2 7 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause214 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 1 6 = 1) (v3 : P.lt 6 0 1 = true) : False := by
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 1 0 1 0 7 <|
    h.k2 6 (by decide) 0 1 0 1 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause215 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 6 = 1) (v3 : P.lt 6 0 1 = true) : False := by
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 1 0 1 0 7 <|
    h.k2 6 (by decide) 0 1 0 1 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause216 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 6 0 3 = true) : False := by
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 1 0 3 0 7 <|
    h.k2 6 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause217 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 6 0 3 = false) : False := by
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 1 0 3 0 7 <|
    h.k2 6 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause218 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 6 0 3 = true) : False := by
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 1 0 3 0 7 <|
    h.k2 6 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause219 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 6 0 3 = true) : False := by
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 1 0 3 0 7 <|
    h.k2 6 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause220 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 1 6 = 1) (v4 : P.lt 6 1 3 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.sgn_anti 1 6 (by decide)
  have rev4 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 2 0 3 1 2 <|
    h.k2 6 (by decide) 0 2 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause221 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 1 6 = 1) (v5 : P.lt 6 0 1 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.lt 6 0 2 = true) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have rev7 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 2 0 3 1 2 <|
    h.k2 6 (by decide) 0 2 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause222 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 2 3 6 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 6 1 3 = true) (v7 : P.sgn 2 6 = -1) (v8 : P.lt 6 1 2 = false) : False := by
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 6 (by decide)
  have rev8 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 1 1 3 2 7 <|
    h.k2 6 (by decide) 0 1 1 3 2 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause223 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.sgn 1 6 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 6 1 3 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 6 1 2 = false) (v6 : P.lt 6 2 3 = false) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 2 1 3 1 2 <|
    h.k2 6 (by decide) 0 2 1 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause224 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 6 = false) (v1 : P.sgn 1 6 = 1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 6 1 3 = false) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 6 3 4 = true) : False := by
  have rev0 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 3 1 3 3 4 <|
    h.k2 6 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause225 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 6 = true) (v1 : P.lt 4 1 6 = false) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 3 6 = -1) (v4 : P.lt 6 1 3 = false) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 6 3 4 = true) : False := by
  have rev0 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 0 3 1 3 3 4 <|
    h.k2 6 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause226 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 4 6 7 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 6 0 3 = true) (v7 : P.sgn 4 6 = 1) (v8 : P.lt 6 0 4 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have rev8 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 1 3 0 7 3 4 <|
    h.k2 6 (by decide) 1 3 0 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause227 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 4 6 7 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 4 6 = 1) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 6 1 3 0 7 3 4 <|
    h.k2 6 (by decide) 1 3 0 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause228 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 0 5 6 = false) (v3 : P.lt 4 6 7 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 6 0 4 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 1 4 0 7 4 5 <|
    h.k2 6 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause229 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 6 7 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  have rev0 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 6 1 3 2 7 3 4 <|
    h.k2 6 (by decide) 1 3 2 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, rev8, v8] at equation

private theorem clause230 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 3 6 7 = true) (v5 : P.lt 4 6 7 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 4 6 = 1) : False := by
  have rev0 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 6 1 3 2 7 3 4 <|
    h.k2 6 (by decide) 1 3 2 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9] at equation

private theorem clause231 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 4 6 7 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 4 6 = 1) : False := by
  have rev0 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have equation := k2Parity P 6 1 3 2 7 3 4 <|
    h.k2 6 (by decide) 1 3 2 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause232 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 4 6 7 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 4 6 = 1) (v5 : P.lt 6 2 4 = true) : False := by
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 1 4 2 7 4 5 <|
    h.k2 6 (by decide) 1 4 2 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause233 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 6 3 4 = true) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 6 3 4 3 4 4 5 <|
    h.k2 6 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause234 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) (v1 : P.sgn 1 7 = -1) (v2 : P.lt 7 1 3 = true) : False := by
  have rev0 := P.sgn_anti 3 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have equation := h.k1 7 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause235 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 1 4 7 = false) (v2 : P.sgn 1 7 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.lt 7 1 3 = true) (v5 : P.sgn 4 7 = 1) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have equation := k2Parity P 7 0 3 0 1 3 4 <|
    h.k2 7 (by decide) 0 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause236 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 1 4 7 = false) (v3 : P.lt 1 5 7 = false) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = -1) (v7 : P.lt 7 1 5 = true) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 7 1 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 4 0 1 4 5 <|
    h.k2 7 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause237 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 5 7 = 1) (v5 : P.lt 7 1 5 = true) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 7 1 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 5 0 1 5 6 <|
    h.k2 7 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause238 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 7 3 4 = true) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 3 0 3 3 4 <|
    h.k2 7 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause239 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.lt 7 3 4 = true) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 3 0 3 3 4 <|
    h.k2 7 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause240 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 4 7 = 1) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := k2Parity P 7 0 3 0 3 3 4 <|
    h.k2 7 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause241 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 4 7 = -1) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := k2Parity P 7 0 3 0 3 3 4 <|
    h.k2 7 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause242 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 5 7 = -1) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 0 4 0 3 4 5 <|
    h.k2 7 (by decide) 0 4 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause243 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 4 7 = 1) (v6 : P.lt 7 3 4 = true) (v7 : P.sgn 5 7 = -1) (v8 : P.lt 7 3 5 = true) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 5 7 (by decide)
  have rev8 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 4 0 3 4 5 <|
    h.k2 7 (by decide) 0 4 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause244 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.lt 7 3 4 = false) (v7 : P.sgn 5 7 = -1) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 0 4 0 3 4 5 <|
    h.k2 7 (by decide) 0 4 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause245 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.lt 7 3 4 = false) (v7 : P.sgn 5 7 = 1) (v8 : P.lt 7 3 5 = false) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 5 7 (by decide)
  have rev8 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 4 0 3 4 5 <|
    h.k2 7 (by decide) 0 4 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause246 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 4 7 = 1) (v6 : P.lt 7 3 4 = true) (v7 : P.sgn 5 7 = 1) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 0 4 0 3 4 5 <|
    h.k2 7 (by decide) 0 4 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause247 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.lt 7 3 4 = false) (v7 : P.sgn 5 7 = -1) : False := by
  have rev0 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 0 4 0 3 4 5 <|
    h.k2 7 (by decide) 0 4 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause248 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 5 7 = 1) (v5 : P.lt 7 3 5 = false) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause249 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 5 7 = 1) (v6 : P.lt 7 3 5 = true) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause250 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause251 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 1 7 = false) (v2 : P.sgn 1 7 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.lt 7 1 3 = true) (v5 : P.sgn 4 7 = 1) (v6 : P.lt 7 3 4 = false) : False := by
  have rev0 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 3 1 3 3 4 <|
    h.k2 7 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause252 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 4 1 7 = false) (v2 : P.lt 3 2 7 = false) (v3 : P.lt 4 2 7 = false) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.lt 7 1 3 = false) (v7 : P.sgn 4 7 = -1) : False := by
  have rev0 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 7 (by decide)
  have equation := k2Parity P 7 2 3 1 2 3 4 <|
    h.k2 7 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause253 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 5 7 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 5 2 7 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  have rev0 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 2 5 1 2 5 6 <|
    h.k2 7 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause254 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 5 7 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 5 2 7 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 5 7 = -1) (v5 : P.lt 7 1 5 = true) : False := by
  have rev0 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 7 1 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 2 5 1 2 5 6 <|
    h.k2 7 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause255 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 5 7 = 1) : False := by
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 3 4 3 4 4 5 <|
    h.k2 7 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause256 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 6 7 = true) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 4 7 = 1) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 5 7 = 1) : False := by
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause257 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 6 7 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 5 7 = 1) (v7 : P.lt 7 3 5 = true) : False := by
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause258 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 6 7 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 5 7 = -1) : False := by
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have equation := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause259 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 6 7 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 4 5 = true) : False := by
  have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 4 5 4 5 5 6 <|
    h.k2 7 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause260 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 4 5 = true) : False := by
  have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 4 5 4 5 5 6 <|
    h.k2 7 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex4, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause261 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) : False := by
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 0 .tail .head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3] at equation

private theorem clause262 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = false) : False := by
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 0 .tail .head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3] at equation

private theorem clause263 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = true) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) : False := by
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 0 .tail .head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3] at equation

private theorem clause264 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = true) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = false) : False := by
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 0 .tail .head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3] at equation

private theorem clause265 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 3 6 7 = true) (v6 : P.lt 2 3 5 = false) (v7 : P.lt 2 3 6 = true) (v8 : P.lt 3 2 7 = true) : False := by
  have rev2 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev8 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 3 .tail (.cross 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6, ← rev7, v7, ← rev8, v8])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6, ← rev7, v7, ← rev8, v8] at equation

private theorem clause266 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 2 3 5 = false) (v6 : P.lt 2 3 6 = false) : False := by
  have rev2 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 3 .tail (.cross 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause267 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 2 3 5 = false) (v6 : P.lt 2 3 6 = true) (v7 : P.lt 3 2 7 = false) : False := by
  have rev2 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 3 .tail (.cross 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6, ← rev7, v7])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause268 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = true) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 3 6 7 = true) (v6 : P.lt 2 3 5 = false) (v7 : P.lt 2 3 6 = true) (v8 : P.lt 3 2 7 = true) : False := by
  have rev2 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev8 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 3 .tail (.cross 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6, ← rev7, v7, ← rev8, v8])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6, ← rev7, v7, ← rev8, v8] at equation

private theorem clause269 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = true) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 2 3 5 = false) (v6 : P.lt 2 3 6 = false) : False := by
  have rev2 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 3 .tail (.cross 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause270 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = true) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 2 3 5 = false) (v6 : P.lt 2 3 6 = true) (v7 : P.lt 3 2 7 = false) : False := by
  have rev2 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 3 .tail (.cross 7)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6, ← rev7, v7])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause271 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 6 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1 = true) (v2 : P.lt 5 2 7 = false) : False := by
  have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 7 .tail .head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2] at equation

private theorem clause272 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 6 = true) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1 = false) (v2 : P.lt 5 2 7 = false) : False := by
  have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 7 .tail .head
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2] at equation

private theorem clause273 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 6 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) (v2 : P.lt 5 2 7 = false) : False := by
  have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 7 .tail (.cross 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2] at equation

private theorem clause274 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 6 = true) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) (v2 : P.lt 5 2 7 = false) : False := by
  have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have equation := chosenColours_spec P h 5 5 6 2 (by unfold IsTriangle; decide) 7 .tail (.cross 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp +decide [ptLt, v0, v1, ← rev2, v2])
  simp +decide [Colouring.at, sideCounts, meetsSide, sideBetween, Inst.isAt, Inst.indep,
    Inst.tail, Inst.head, sevenVertex4, v0, v1, ← rev2, v2] at equation

private theorem clause275 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 5 7 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 5 1 3 = false) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 1 4 5
  · exact clause2 P h hp v0 v1
  · exact clause204 P h hp v3 v4 v2

private theorem clause276 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 7 1 5 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause199 P h v0 hp v1 v4 v5 v6 v7 v3
  · exact clause3 P h hp v2 v1

private theorem clause277 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 6 = false) (v1 : P.lt 6 1 3 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 1 4 6
  · exact clause224 P h hp v3 v4 v1 v5 v2
  · exact clause225 P h hp v0 v3 v4 v1 v5 v2

private theorem clause278 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 5 6 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 4 5 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause108 P h v2 v4 v6 v7 hp v8 v1
  · exact clause191 P h hp v0 v4 v5 v6 v9 v3 v10 v2

private theorem clause279 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 6 = false) (v1 : P.lt 4 1 7 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 3 = true) (v4 : P.lt 6 0 4 = false) (v5 : P.lt 7 1 3 = false) (v6 : P.lt 7 1 4 = false) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 1 4 = 1) (v9 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 1 4
  · exact clause92 P h v3 v5 v0 hp v1 v6 v8 v9 v7
  · exact clause27 P h v2 hp v4

private theorem clause280 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 1 5 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 6 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause95 P h v1 v3 hp v2 v8 v9
  · exact clause90 P h hp v2 v4 v5 v6 v7 v0

private theorem clause281 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 5 = false) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 2 3 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause95 P h v4 v7 hp v6 v10 v11
  · exact clause104 P h hp v6 v2 v5 v3 v8 v9 v10 v0 v11 v1

private theorem clause282 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause99 P h v3 v5 hp v4 v2 v6 v7 v8 v9 v0
  · exact clause7 P h hp v1 v2

private theorem clause283 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 1 3 = true) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause131 P h v4 v0 v1 v5 v6 hp
  · exact clause7 P h hp v2 v3

private theorem clause284 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 2 3 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause281 P h v0 v1 hp v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause7 P h hp v2 v3

private theorem clause285 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 1 3 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 1 6
  · exact clause277 P h hp v2 v3 v4 v5 v6
  · exact clause17 P h v0 v1 hp

private theorem clause287 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 7 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 3 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.lt 7 1 3 = false) (v5 : P.lt 7 1 4 = false) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 1 4 = 1) (v8 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 4 1 6
  · exact clause279 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause93 P h v2 v4 hp v0 v5 v7 v8 v6

private theorem clause289 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 1 3 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 7 1 5 = false) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 1 4 = 1) (v8 : P.sgn 1 6 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause280 P h v0 v1 v3 v4 v5 v6 hp v8 v9 v10
  · exact clause91 P h v2 v7 hp

private theorem clause290 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 1 4 7 = true) (v3 : P.lt 1 6 7 = true) (v4 : P.lt 5 1 3 = false) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 7 1 5 = true) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause275 P h v1 v2 v4 hp v8
  · exact clause276 P h v0 v1 v3 v5 v6 v7 hp v9

private theorem clause291 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 2 7 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1 = true) (v2 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 6
  · exact clause271 P h hp v1 v0
  · exact clause274 P h hp v2 v0

private theorem clause292 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 2 7 = false) (v1 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1 = false) (v2 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 6
  · exact clause273 P h hp v2 v0
  · exact clause272 P h hp v1 v0

private theorem clause293 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 1 7
  · exact clause251 P h v0 hp v5 v6 v3 v7 v4
  · exact clause13 P h v1 hp v2

private theorem clause296 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 4 2 7 = false) (v4 : P.lt 7 1 3 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 1 7
  · exact clause252 P h v0 hp v1 v3 v5 v6 v4 v7
  · exact clause18 P h v2 v3 hp

private theorem clause297 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 3 = true) (v4 : P.lt 6 0 4 = false) (v5 : P.lt 7 1 3 = false) (v6 : P.lt 7 1 4 = false) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 1 4 = 1) (v9 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 4 1 7
  · exact clause287 P h hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause13 P h v0 hp v1

private theorem clause299 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 7 1 5 = true) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause236 P h v2 v3 v0 hp v6 v7 v8 v5
  · exact clause254 P h hp v1 v4 v6 v8 v5

private theorem clause300 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 5 2 7 = false) (v3 : P.lt 7 1 5 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause237 P h v1 hp v0 v4 v5 v3
  · exact clause253 P h hp v0 v2 v4 v5

private theorem clause303 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 7 1 5 = true) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause290 P h v0 hp v1 v2 v3 v4 v6 v7 v9 v10
  · exact clause254 P h hp v2 v5 v8 v10 v6

private theorem clause304 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 4 2 7 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause30 P h v5 v6 hp
  · exact clause105 P h v1 v2 v3 hp v4 v7 v8 v0 v9

private theorem clause308 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 4 2 7 = false) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause193 P h v1 hp v8 v10 v5 v11
  · exact clause106 P h v2 v6 v3 v4 hp v5 v7 v8 v0 v9

private theorem clause309 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 4 2 7 = false) (v3 : P.lt 4 6 7 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause193 P h v0 hp v4 v6 v2 v7
  · exact clause232 P h v0 v1 v3 v5 v7 hp

private theorem clause310 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 5 6 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = false) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause193 P h v0 hp v5 v8 v3 v9
  · exact clause278 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause311 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 7 1 4 = true) (v6 : P.lt 7 4 5 = true) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 1 5
  · exact clause32 P h v5 v6 hp
  · exact clause299 P h v0 v1 v2 v3 v4 hp v7 v8 v9

private theorem clause314 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 7 1 4 = true) (v7 : P.lt 7 4 5 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 1 5
  · exact clause32 P h v6 v7 hp
  · exact clause303 P h v0 v1 v2 v3 v4 v5 hp v8 v9 v10 v11

private theorem clause315 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 1 3 = false) (v3 : P.lt 5 0 7 = false) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 6 1 2 = false) (v6 : P.lt 6 0 2 = true) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 1 4 = 1) (v9 : P.sgn 1 6 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 1 5
  · exact clause289 P h v0 v1 v2 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause300 P h v0 v3 v4 hp v7 v12

private theorem clause316 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 7 = false) (v2 : P.lt 6 0 2 = true) (v3 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = true) (v4 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1
  · exact clause263 P h v3 hp v0 v2
  · exact clause291 P h v1 hp v4

private theorem clause317 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = true) (v4 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1
  · exact clause264 P h v3 hp v0 v2
  · exact clause291 P h v1 hp v4

private theorem clause318 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 7 = false) (v2 : P.lt 6 0 2 = true) (v3 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = false) (v4 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1
  · exact clause292 P h v1 hp v4
  · exact clause261 P h v3 hp v0 v2

private theorem clause319 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0 = false) (v4 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 1
  · exact clause292 P h v1 hp v4
  · exact clause262 P h v3 hp v0 v2

private theorem clause320 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause11 P h v0 v1 hp
  · exact clause34 P h v0 hp v2

private theorem clause321 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 2 6 = false) : False := by
  cases hp : P.lt 4 0 2
  · exact clause14 P h hp v3 v2
  · exact clause12 P h v0 v1 hp

private theorem clause323 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 4 2 7 = false) : False := by
  cases hp : P.lt 4 0 2
  · exact clause15 P h hp v3 v2
  · exact clause12 P h v0 v1 hp

private theorem clause324 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 4 2 7 = false) (v3 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause15 P h hp v2 v1
  · exact clause34 P h v0 hp v3

private theorem clause325 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause98 P h hp v3 v4 v0
  · exact clause12 P h v1 v2 hp

private theorem clause326 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause98 P h hp v3 v4 v0
  · exact clause34 P h v1 hp v2

private theorem clause327 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 7 1 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause182 P h v3 v0 v4 v7 v5 v1 v6 hp
  · exact clause12 P h v1 v2 hp

private theorem clause332 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 2 3 4 = false) (v4 : P.lt 2 3 5 = false) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 7 1 4 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 3 = -1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause314 P h v0 v1 v2 hp v5 v7 v8 v9 v10 v11 v13 v14
  · exact clause129 P h hp v3 v4 v6 v12 v13

private theorem clause333 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 2 3 4 = false) (v4 : P.lt 2 3 5 = true) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 7 1 4 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 3 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause314 P h v0 v1 v2 hp v5 v6 v7 v8 v9 v10 v12 v13
  · exact clause130 P h hp v3 v4 v11 v12

private theorem clause336 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 1 2 = false) (v9 : P.lt 6 0 2 = true) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 1 4 = 1) (v12 : P.sgn 1 6 = 1) (v13 : P.sgn 2 3 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = -1) (v16 : P.sgn 3 5 = 1) (v17 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause315 P h v0 v5 hp v6 v7 v8 v9 v10 v11 v12 v14 v15 v17
  · exact clause283 P h v1 v2 v3 v4 hp v13 v16

private theorem clause337 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause209 P h v3 v5 v2 hp
  · exact clause87 P h v0 v1 hp v4

private theorem clause338 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 1 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause210 P h v3 v5 hp v2
  · exact clause87 P h v0 v1 hp v4

private theorem clause339 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause214 P h v0 v3 hp v1
  · exact clause87 P h v1 v2 hp v4

private theorem clause340 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause215 P h v0 v3 hp v1
  · exact clause87 P h v1 v2 hp v4

private theorem clause341 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 1 3 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause220 P h v0 v5 v8 hp v4 v7 v3
  · exact clause87 P h v1 v2 hp v6

private theorem clause342 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause221 P h v1 v0 v5 v8 hp v2 v7 v4
  · exact clause87 P h v2 v3 hp v6

private theorem clause343 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 6 0 1 = true) (v5 : P.lt 6 1 2 = false) (v6 : P.lt 6 1 3 = true) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause222 P h v0 v2 v1 v3 hp v9 v6 v8 v5
  · exact clause87 P h v4 v5 hp v7

private theorem clause344 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 1 3 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause223 P h v0 hp v7 v3 v6 v2 v4
  · exact clause87 P h v1 v2 hp v5

private theorem clause345 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 1 3 = false) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause285 P h v0 v1 v4 v5 hp v7 v8
  · exact clause87 P h v2 v3 hp v6

private theorem clause346 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 1 3 = true) (v5 : P.lt 6 0 4 = false) (v6 : P.lt 7 1 3 = false) (v7 : P.lt 7 1 4 = false) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 1 4 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause297 P h v0 v1 v2 v4 v5 v6 v7 v8 v9 hp
  · exact clause87 P h v2 v3 hp v8

private theorem clause350 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 1 = true) (v9 : P.lt 6 1 2 = false) (v10 : P.lt 6 0 2 = true) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 1 4 = 1) (v13 : P.sgn 2 3 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = -1) (v16 : P.sgn 3 5 = 1) (v17 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause336 P h v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 hp v13 v14 v15 v16 v17
  · exact clause87 P h v8 v9 hp v11

private theorem clause351 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 5 2 7 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause6 P h v0 hp v1
  · exact clause109 P h v2 v3 v4 hp

private theorem clause355 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 2 7 = true) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause110 P h v0 v1 v2 hp
  · exact clause111 P h v0 v1 v2 hp

private theorem clause358 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 4 6 7 = false) (v3 : P.lt 5 2 7 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause309 P h v0 hp v1 v2 v4 v6 v7 v8
  · exact clause206 P h hp v5 v9 v3

private theorem clause359 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = false) (v3 : P.lt 4 6 7 = false) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause309 P h v0 hp v2 v3 v5 v7 v8 v9
  · exact clause310 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9

private theorem clause360 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause338 P h v0 v1 hp v3 v4 v5
  · exact clause26 P h v0 hp v2

private theorem clause361 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 6 0 1 = true) (v5 : P.lt 6 1 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause338 P h v4 v5 hp v6 v7 v9
  · exact clause343 P h v0 v1 v2 v3 v4 v5 hp v7 v8 v9

private theorem clause362 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 4 = false) (v5 : P.lt 7 1 3 = false) (v6 : P.lt 7 1 4 = false) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 1 4 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause338 P h v2 v3 hp v7 v8 v10
  · exact clause346 P h v0 v1 v2 v3 hp v4 v5 v6 v8 v9

private theorem clause364 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause341 P h v0 v1 v2 v3 hp v5 v6 v7 v8
  · exact clause26 P h v1 hp v4

private theorem clause367 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause344 P h v0 v1 v2 hp v4 v5 v6 v7
  · exact clause26 P h v1 hp v3

private theorem clause371 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 1 2 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 1 = true) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 3 = true) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 3 = -1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause345 P h v3 v4 v5 v6 hp v7 v9 v12 v13
  · exact clause132 P h hp v8 v0 v10 v12 v1 v11 v2

private theorem clause375 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 3 6 7 = true) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 2 3 = false) (v10 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0
  · exact clause265 P h hp v10 v6 v2 v9 v4 v0 v1 v3
  · exact clause317 P h v5 v7 v8 hp v10

private theorem clause377 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 2 3 = true) (v8 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0
  · exact clause266 P h hp v8 v4 v2 v7 v0 v1
  · exact clause317 P h v3 v5 v6 hp v8

private theorem clause378 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = false) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0
  · exact clause267 P h hp v9 v5 v2 v8 v0 v1 v3
  · exact clause316 P h v4 v6 v7 hp v9

private theorem clause382 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0
  · exact clause318 P h v4 v6 v7 hp v9
  · exact clause270 P h hp v9 v5 v2 v8 v0 v1 v3

private theorem clause383 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 3 6 7 = true) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 2 3 = false) (v10 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0
  · exact clause319 P h v5 v7 v8 hp v10
  · exact clause268 P h hp v10 v6 v2 v9 v4 v0 v1 v3

private theorem clause384 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 2 3 = true) (v8 : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7 = true) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).v 0
  · exact clause319 P h v3 v5 v6 hp v8
  · exact clause269 P h hp v8 v4 v2 v7 v0 v1

private theorem clause386 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause100 P h v3 v1 v4 v2 hp v5 v0

private theorem clause387 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause101 P h v3 v1 v2 hp v4 v0

private theorem clause388 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause102 P h v2 v0 v3 v1 hp v4

private theorem clause389 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause103 P h v1 hp v2 v0

private theorem clause390 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 2 7 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause107 P h v1 v5 v2 v3 v4 hp v6 v0 v7

private theorem clause391 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 7 = false) (v1 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause112 P h v1 hp v0

private theorem clause392 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause113 P h v2 v0 v1 v3 hp v4

private theorem clause393 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause114 P h v2 v0 hp v4 v3 v1

private theorem clause394 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 2 3 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause115 P h v2 v0 v3 hp v5 v4 v1

private theorem clause395 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 7 = true) (v1 : P.lt 7 1 3 = false) (v2 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause116 P h v1 v2 hp v0

private theorem clause396 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 3 = false) (v1 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause117 P h v0 v1 hp

private theorem clause397 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause282 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause398 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause284 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause399 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 4 2 7 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause304 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause401 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 4 2 7 = false) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause308 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10

private theorem clause402 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause325 P h v0 v1 v2 hp v3

private theorem clause403 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause326 P h v0 v1 v2 hp v3

private theorem clause408 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 2 3 4 = false) (v4 : P.lt 2 3 5 = false) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 7 1 4 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause332 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13

private theorem clause409 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 2 3 4 = false) (v4 : P.lt 2 3 5 = true) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 7 1 4 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause333 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12

private theorem clause412 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 1 = true) (v9 : P.lt 6 1 2 = false) (v10 : P.lt 6 0 2 = true) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 1 4 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 5 = 1) (v16 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause350 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v16

private theorem clause413 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 1 2 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 1 = true) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 3 = true) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause94 P h hp
  · exact clause371 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12

private theorem clause414 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 7 1 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 1 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause89 P h hp v2 v3 v5 v6 v0
  · exact clause320 P h v1 hp v4

private theorem clause417 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 7 = false) (v4 : P.lt 7 1 3 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause296 P h v0 v1 hp v3 v4 v5 v7 v8
  · exact clause86 P h v2 hp v6

private theorem clause419 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.sgn 1 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause321 P h v0 hp v1 v2
  · exact clause86 P h v0 hp v3

private theorem clause420 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 4 2 7 = false) (v3 : P.sgn 1 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause323 P h v0 hp v1 v2
  · exact clause86 P h v0 hp v3

private theorem clause421 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 7 1 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause86 P h v1 hp v4

private theorem clause429 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause389 P h v0 hp v3
  · exact clause86 P h v1 hp v2

private theorem clause430 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause389 P h v0 hp v3
  · exact clause320 P h v1 hp v2

private theorem clause431 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause402 P h v0 v1 hp v3
  · exact clause86 P h v1 hp v2

private theorem clause432 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 1 = true) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 3 = true) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause413 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9 v11 v12 v13
  · exact clause86 P h v3 hp v10

private theorem clause434 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 4 6 7 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause5 P h v0 hp v1
  · exact clause231 P h v1 hp v2 v3 v5 v6 v4 v7

private theorem clause437 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 2 7 = false) (v3 : P.lt 4 6 7 = false) (v4 : P.lt 5 2 7 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause5 P h v0 hp v1
  · exact clause358 P h hp v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause438 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = false) (v4 : P.lt 4 6 7 = false) (v5 : P.lt 7 4 5 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause5 P h v0 hp v1
  · exact clause359 P h hp v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause440 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 4 2 7 = false) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause5 P h v0 hp v1
  · exact clause401 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause441 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 4 6 7 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause192 P h hp v5 v6 v3 v7 v2 v4
  · exact clause4 P h v0 hp v1

private theorem clause442 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 4 6 7 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause229 P h v1 v2 hp v4 v3 v5 v6 v7 v8
  · exact clause4 P h v0 hp v1

private theorem clause445 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 2 7 = false) (v5 : P.lt 4 6 7 = false) (v6 : P.lt 5 2 7 = true) (v7 : P.lt 6 2 3 = true) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause230 P h v0 v1 hp v3 v2 v5 v10 v11 v7 v13
  · exact clause358 P h hp v4 v5 v6 v8 v9 v10 v12 v13 v14

private theorem clause446 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 2 7 = false) (v5 : P.lt 4 6 7 = false) (v6 : P.lt 6 2 3 = true) (v7 : P.lt 7 4 5 = true) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause230 P h v0 v1 hp v3 v2 v5 v10 v11 v6 v13
  · exact clause359 P h hp v3 v4 v5 v7 v8 v9 v10 v12 v13

private theorem clause448 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 3 6 7 = true) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 2 3 = false) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7
  · exact clause375 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause383 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause450 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 2 3 = true) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7
  · exact clause377 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause384 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause451 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) : False := by
  cases hp : (chosenColours P h 5 5 6 2 (by unfold IsTriangle; decide)).x 3 7
  · exact clause378 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause382 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp

private theorem clause453 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 1 3 = true) (v2 : P.lt 7 1 4 = false) (v3 : P.sgn 1 4 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause88 P h v0 v1 v2 hp v3

private theorem clause454 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 1 3 = true) (v1 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause234 P h v1 hp v0

private theorem clause455 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 1 3 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause235 P h v1 v0 hp v3 v2 v4

private theorem clause456 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause293 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause458 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 7 1 4 = true) (v6 : P.lt 7 4 5 = true) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause311 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause460 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause337 P h v0 v1 v2 v3 hp v4

private theorem clause461 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause339 P h v0 v1 v2 v3 hp

private theorem clause462 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause340 P h v0 v1 v2 v3 hp

private theorem clause463 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause342 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause464 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause360 P h v0 v1 v2 v3 hp v4

private theorem clause465 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 6 0 1 = true) (v5 : P.lt 6 1 2 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause361 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause466 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 4 = false) (v5 : P.lt 7 1 3 = false) (v6 : P.lt 7 1 4 = false) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 1 4 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause362 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9

private theorem clause467 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause364 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause469 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause367 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause475 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 2 3 4 = false) (v4 : P.lt 2 3 5 = false) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 7 1 4 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause408 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12

private theorem clause476 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 2 3 4 = false) (v4 : P.lt 2 3 5 = true) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 7 1 4 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause409 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11

private theorem clause479 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 1 = true) (v9 : P.lt 6 1 2 = false) (v10 : P.lt 6 0 2 = true) (v11 : P.sgn 1 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause412 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15

private theorem clause480 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 7 1 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 4 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause414 P h v0 v1 v2 v3 v4 hp v5

private theorem clause483 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 7 = false) (v4 : P.lt 7 1 3 = false) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause417 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause492 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 1 = true) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 3 = true) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause85 P h hp
  · exact clause432 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12

private theorem clause495 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 3 6 7 = true) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 3 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 2 3 = false) : False := by
  cases hp : P.lt 5 0 2
  · exact clause20 P h hp v7 v5
  · exact clause448 P h v0 v1 v2 v3 v4 hp v6 v7 v8 v9

private theorem clause496 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 2 3 = true) : False := by
  cases hp : P.lt 5 0 2
  · exact clause20 P h hp v5 v3
  · exact clause450 P h v0 v1 v2 hp v4 v5 v6 v7

private theorem clause498 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 5 0 7 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 2 7 = true) (v6 : P.lt 6 0 2 = true) (v7 : P.lt 6 2 3 = true) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause397 P h v0 v1 v2 hp v4 v6 v7 v8 v9
  · exact clause19 P h hp v5 v3

private theorem clause499 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 6 1 2 = false) (v6 : P.lt 6 0 2 = true) (v7 : P.lt 6 2 3 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause398 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v9 v10
  · exact clause198 P h v8 v11 v9 hp

private theorem clause502 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 2 = true) (v7 : P.lt 6 2 3 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause451 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause198 P h v8 v10 v9 hp

private theorem clause505 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 5 0 7 = false) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 0 1 = true) (v8 : P.lt 6 1 2 = false) (v9 : P.lt 6 0 2 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 1 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause479 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v11 v12 v13 v14 v15
  · exact clause198 P h v10 v15 v12 hp

private theorem clause507 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 5 2 7 = false) (v4 : P.lt 6 0 1 = true) (v5 : P.lt 6 1 2 = false) (v6 : P.lt 7 1 4 = true) (v7 : P.lt 7 4 5 = true) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause461 P h hp v4 v5 v8
  · exact clause458 P h v0 hp v1 v2 v3 v6 v7 v9 v10

private theorem clause510 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 0 1 = true) (v8 : P.lt 6 1 2 = false) (v9 : P.lt 7 1 4 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause461 P h hp v7 v8 v12
  · exact clause475 P h v0 v1 hp v2 v3 v4 v5 v6 v9 v10 v11 v13 v14

private theorem clause511 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = true) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 1 = true) (v7 : P.lt 6 1 2 = false) (v8 : P.lt 7 1 4 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause461 P h hp v6 v7 v11
  · exact clause476 P h v0 v1 hp v2 v3 v4 v5 v8 v9 v10 v12 v13

private theorem clause513 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 0 1 = true) (v4 : P.lt 6 1 2 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause465 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause462 P h hp v3 v4 v5

private theorem clause518 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 1 = true) (v7 : P.lt 6 1 2 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 1 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause505 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v15
  · exact clause462 P h hp v6 v7 v10

private theorem clause519 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 2 3 6 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 5 0 3 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 2 7 = true) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause498 P h v2 v3 v4 v6 hp v7 v8 v9 v10 v11
  · exact clause392 P h v0 v1 v5 hp v12

private theorem clause520 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause499 P h v0 v1 v2 v3 hp v6 v7 v8 v9 v10 v11 v12
  · exact clause23 P h hp v5 v4

private theorem clause521 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = false) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 1 2 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause499 P h v0 v1 v2 v3 hp v7 v8 v9 v10 v11 v12 v13
  · exact clause502 P h v0 v1 v4 v5 hp v6 v8 v9 v10 v11 v13

private theorem clause526 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 1 = true) (v8 : P.lt 6 1 2 = false) (v9 : P.lt 7 1 4 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause510 P h v0 v1 v2 v3 v4 hp v5 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause23 P h hp v6 v5

private theorem clause527 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 2 3 6 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 3 2 7 = true) (v7 : P.lt 3 6 7 = true) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 5 2 7 = false) (v10 : P.lt 6 0 1 = true) (v11 : P.lt 6 1 2 = false) (v12 : P.lt 6 0 2 = false) (v13 : P.lt 6 2 3 = false) (v14 : P.lt 7 1 4 = true) (v15 : P.lt 7 4 5 = true) (v16 : P.sgn 0 5 = 1) (v17 : P.sgn 0 6 = 1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause510 P h v0 v1 v2 v3 v8 hp v9 v10 v11 v14 v15 v16 v17 v18 v19
  · exact clause495 P h v3 v4 v5 v6 v7 v8 hp v9 v12 v13

private theorem clause528 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 2 3 6 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 1 = true) (v9 : P.lt 6 1 2 = false) (v10 : P.lt 6 0 2 = false) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 7 1 4 = true) (v13 : P.lt 7 4 5 = true) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause510 P h v0 v1 v2 v3 v6 hp v7 v8 v9 v12 v13 v14 v15 v16 v17
  · exact clause496 P h v3 v4 v5 v6 hp v7 v10 v11

private theorem clause541 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause167 P h v0 v3 v4 hp v5 v2
  · exact clause403 P h v0 v1 v4 hp

private theorem clause542 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 4 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause180 P h v0 v3 hp
  · exact clause403 P h v0 v1 v2 hp

private theorem clause543 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 4 0 1 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 7 1 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 4 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause181 P h v4 v0 v5 v7 v6 v2 hp v3
  · exact clause403 P h v1 v2 v5 hp

private theorem clause544 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 7 1 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 4 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause183 P h v3 v4 v6 v5 v1 hp v2
  · exact clause403 P h v0 v1 v4 hp

private theorem clause545 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 4 0 1 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 2 7 = true) (v5 : P.lt 4 6 7 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause441 P h v0 v1 v3 v4 v5 hp v7 v8
  · exact clause403 P h v0 v2 v6 hp

private theorem clause546 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 2 7 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause161 P h v3 v5 hp v2
  · exact clause429 P h v0 v1 v4 hp

private theorem clause547 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 0 7 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause162 P h v3 v5 v2 hp
  · exact clause429 P h v0 v1 v4 hp

private theorem clause548 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 4 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause163 P h v0 v2 hp
  · exact clause429 P h v0 v1 v3 hp

private theorem clause549 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 4 2 7 = false) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause390 P h v0 v1 v2 v4 v5 v6 hp v8
  · exact clause429 P h v0 v3 v7 hp

private theorem clause550 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 4 2 7 = false) (v6 : P.lt 6 2 3 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause399 P h v0 v1 v2 v4 v5 v6 v7 hp v9
  · exact clause429 P h v0 v3 v8 hp

private theorem clause551 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 7 1 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause421 P h v0 v2 v3 v4 v5 hp v6
  · exact clause429 P h v1 v2 v5 hp

private theorem clause553 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 7 = false) (v4 : P.lt 4 6 7 = false) (v5 : P.lt 5 2 7 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause437 P h v0 v1 v3 v4 v5 hp v7 v8 v9 v10 v11
  · exact clause429 P h v0 v2 v6 hp

private theorem clause554 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 2 7 = false) (v5 : P.lt 4 6 7 = false) (v6 : P.lt 7 4 5 = true) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause438 P h v0 v1 v3 v4 v5 v6 hp v8 v9 v10 v11
  · exact clause429 P h v0 v2 v7 hp

private theorem clause556 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 4 2 7 = false) (v7 : P.lt 6 2 3 = false) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause440 P h v0 v1 v2 v3 v5 v6 v7 hp v9 v10 v11
  · exact clause429 P h v0 v4 v8 hp

private theorem clause557 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = false) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 2 7 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause445 P h v1 v2 v3 v5 v6 v7 v8 v9 hp v11 v12 v13 v14 v15 v16
  · exact clause429 P h v0 v4 v10 hp

private theorem clause558 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = false) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 6 2 3 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause446 P h v1 v2 v3 v5 v6 v7 v8 v9 hp v11 v12 v13 v14 v15
  · exact clause429 P h v0 v4 v10 hp

private theorem clause559 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = true) (v2 : P.sgn 0 4 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause163 P h v0 v2 hp
  · exact clause430 P h v0 v1 v2 hp

private theorem clause563 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 1 4 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause180 P h v0 v2 hp
  · exact clause431 P h v0 v1 v2 hp

private theorem clause564 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 4 0 1 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 7 1 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 4 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause324 P h v2 v3 hp v5
  · exact clause543 P h v0 v1 v2 hp v4 v5 v6 v7

private theorem clause565 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 7 1 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 4 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause324 P h v1 v2 hp v4
  · exact clause544 P h v0 v1 hp v3 v4 v5 v6

private theorem clause566 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 4 0 1 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 4 6 7 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause324 P h v2 v3 hp v6
  · exact clause545 P h v0 v1 v2 v4 hp v5 v6 v7 v8

private theorem clause567 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 0 7 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause420 P h v1 v2 hp v4
  · exact clause546 P h v0 v1 hp v3 v4 v5

private theorem clause570 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 3 2 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 7 1 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause483 P h v0 v2 v3 hp v4 v6 v7 v8
  · exact clause546 P h v1 v3 hp v5 v6 v8

private theorem clause579 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 6 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause549 P h v0 v1 v2 v3 v4 hp v5 v7 v8
  · exact clause546 P h v0 v3 hp v6 v7 v9

private theorem clause580 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause550 P h v0 v1 v2 v3 v4 hp v5 v6 v8 v9
  · exact clause546 P h v0 v3 hp v7 v8 v10

private theorem clause582 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 6 7 = false) (v4 : P.lt 5 2 7 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause553 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9 v10 v11
  · exact clause546 P h v0 v2 hp v5 v6 v9

private theorem clause583 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 6 7 = false) (v5 : P.lt 7 4 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause554 P h v0 v1 v2 v3 hp v4 v5 v7 v8 v9 v10 v11
  · exact clause546 P h v0 v2 hp v6 v7 v10

private theorem clause585 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause556 P h v0 v1 v2 v3 v4 v5 hp v6 v8 v9 v10 v11
  · exact clause546 P h v0 v4 hp v7 v8 v10

private theorem clause586 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 5 2 7 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause557 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v10 v11 v12 v13 v14 v15 v16
  · exact clause546 P h v0 v4 hp v9 v10 v14

private theorem clause587 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 6 2 3 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause558 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v10 v11 v12 v13 v14 v15
  · exact clause546 P h v0 v4 hp v9 v10 v14

private theorem clause588 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause194 P h hp v4 v3 v0
  · exact clause33 P h v1 hp v2

private theorem clause589 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 4 6 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause194 P h hp v6 v5 v3
  · exact clause184 P h v0 v1 hp v4 v5 v2 v6

private theorem clause591 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 6 7 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = -1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause194 P h hp v2 v1 v0
  · exact clause259 P h v0 v1 v3 hp

private theorem clause603 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause195 P h hp v3 v2
  · exact clause33 P h v0 hp v1

private theorem clause616 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v3 v2
  · exact clause33 P h v0 hp v1

private theorem clause617 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v6 v5
  · exact clause185 P h v0 v1 hp v4 v5 v3 v6 v2

private theorem clause618 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 6 7 = true) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v6 v5
  · exact clause186 P h v0 v1 v3 hp v4 v5 v6 v2

private theorem clause619 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v6 v5
  · exact clause207 P h v0 v1 v3 hp v4 v7 v2

private theorem clause620 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 6 7 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v2 v1
  · exact clause259 P h v0 v1 v3 hp

private theorem clause621 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v2 v1
  · exact clause260 P h v0 v1 v3 hp

private theorem clause623 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 5 2 7 = false) (v4 : P.lt 6 0 1 = true) (v5 : P.lt 6 1 2 = false) (v6 : P.lt 7 1 4 = true) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v9 v8
  · exact clause507 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v10

private theorem clause625 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = true) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 1 = true) (v7 : P.lt 6 1 2 = false) (v8 : P.lt 7 1 4 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v13 v12
  · exact clause511 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v14

private theorem clause630 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 1 = true) (v8 : P.lt 6 1 2 = false) (v9 : P.lt 7 1 4 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v14 v13
  · exact clause526 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v15

private theorem clause631 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 2 3 6 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 3 2 7 = true) (v7 : P.lt 3 6 7 = true) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 5 2 7 = false) (v10 : P.lt 6 0 1 = true) (v11 : P.lt 6 1 2 = false) (v12 : P.lt 6 0 2 = false) (v13 : P.lt 6 2 3 = false) (v14 : P.lt 7 1 4 = true) (v15 : P.sgn 0 5 = 1) (v16 : P.sgn 0 6 = 1) (v17 : P.sgn 3 5 = -1) (v18 : P.sgn 4 7 = -1) (v19 : P.sgn 4 6 = 1) (v20 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v19 v18
  · exact clause527 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v15 v16 v17 v20

private theorem clause632 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 2 3 6 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 1 = true) (v9 : P.lt 6 1 2 = false) (v10 : P.lt 6 0 2 = false) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 0 6 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v17 v16
  · exact clause528 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v18

private theorem clause635 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 6 7 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v10 v9
  · exact clause583 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10

private theorem clause636 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 6 2 3 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause196 P h hp v14 v13
  · exact clause587 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14

private theorem clause637 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause208 P h v0 v1 v4 hp v5 v6 v2
  · exact clause33 P h v3 hp v4

private theorem clause641 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.lt 7 1 4 = true) (v2 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause31 P h hp v0 v1
  · exact clause454 P h hp v2

private theorem clause648 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 7 = true) (v1 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause395 P h v0 hp v1
  · exact clause454 P h hp v1

private theorem clause649 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 1 4 = false) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause396 P h hp v3
  · exact clause453 P h v0 hp v1 v2

private theorem clause650 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause396 P h hp v2
  · exact clause455 P h v0 v1 hp v2 v3

private theorem clause651 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause396 P h hp v4
  · exact clause456 P h v0 v1 v2 hp v3 v4 v5

private theorem clause652 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 7 1 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 4 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause396 P h hp v5
  · exact clause480 P h v0 v1 hp v2 v3 v4

private theorem clause653 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 1 = true) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 3 4 = true) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause396 P h hp v9
  · exact clause492 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11

private theorem clause655 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 4 = false) (v5 : P.lt 7 1 4 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 1 4 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause466 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v9
  · exact clause454 P h hp v8

private theorem clause664 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 3 2 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause570 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause454 P h hp v6

private theorem clause678 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 1 = true) (v7 : P.lt 6 1 2 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 1 4 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause518 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14
  · exact clause197 P h v9 v14 hp v5

private theorem clause679 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause520 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11
  · exact clause197 P h v9 v11 hp v4

private theorem clause680 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = false) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 1 2 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause521 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12
  · exact clause197 P h v10 v12 hp v6

private theorem clause689 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 5 2 7 = true) (v3 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause355 P h v2 hp v3
  · exact clause351 P h v0 v1 v2 hp v3

private theorem clause693 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 2 3 6 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 5 0 3 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 2 7 = true) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause355 P h v7 hp v10
  · exact clause519 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11

private theorem clause694 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 6 7 = false) (v5 : P.lt 5 2 7 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause635 P h v0 v1 v2 v3 v4 v6 v7 hp v8 v9 v10
  · exact clause582 P h v0 v1 v2 v4 v5 v6 v7 hp v8 v9 v10 v11

private theorem clause695 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 5 2 7 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause636 P h v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 hp v11 v12 v13 v14
  · exact clause586 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15

private theorem clause696 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h hp v0 v1
  · exact clause36 P h hp v1 v2

private theorem clause697 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h hp v0 v1
  · exact clause460 P h hp v0 v2 v3 v4

private theorem clause698 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h hp v2 v3
  · exact clause463 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause699 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h hp v0 v1
  · exact clause464 P h hp v0 v2 v3 v4

private theorem clause703 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h hp v3 v4
  · exact clause513 P h v0 v1 v2 hp v3 v5 v6 v7

private theorem clause711 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 4 = false) (v5 : P.lt 7 1 4 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 1 4 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h hp v2 v3
  · exact clause655 P h v0 v1 hp v2 v4 v5 v6 v7 v8 v9

private theorem clause725 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 1 4 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause25 P h hp v6 v7
  · exact clause678 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause733 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v1 v2
  · exact clause24 P h hp v0 v1

private theorem clause734 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v2 v4
  · exact clause467 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause735 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v2 v5
  · exact clause469 P h v0 hp v1 v3 v4 v6 v7

private theorem clause759 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 5 2 7 = false) (v4 : P.lt 6 1 2 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 7 1 4 = true) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v5 v7
  · exact clause623 P h v0 v1 v2 v3 hp v4 v6 v7 v8 v9 v10

private theorem clause761 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = true) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 1 2 = false) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 7 1 4 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v7 v10
  · exact clause625 P h v0 v1 v2 v3 v4 v5 hp v6 v8 v9 v10 v11 v12 v13 v14

private theorem clause766 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 1 2 = false) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 7 1 4 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v8 v11
  · exact clause630 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v9 v10 v11 v12 v13 v14 v15

private theorem clause767 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 2 3 6 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 3 2 7 = true) (v7 : P.lt 3 6 7 = true) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 5 2 7 = false) (v10 : P.lt 6 1 2 = false) (v11 : P.lt 6 0 2 = false) (v12 : P.lt 6 2 3 = false) (v13 : P.lt 7 1 4 = true) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 4 7 = -1) (v18 : P.sgn 4 6 = 1) (v19 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v11 v15
  · exact clause631 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14 v15 v16 v17 v18 v19

private theorem clause768 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 2 3 6 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 1 2 = false) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 2 3 = true) (v11 : P.lt 7 1 4 = true) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 6 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 4 7 = -1) (v16 : P.sgn 4 6 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v9 v13
  · exact clause632 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17

private theorem clause770 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 1 2 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 3 4 = true) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause35 P h hp v6 v8
  · exact clause653 P h v0 v1 v2 v3 v4 hp v5 v7 v9 v10 v11 v12

private theorem clause794 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause22 P h hp v2 v1
  · exact clause119 P h hp v3 v4 v5 v6 v0

private theorem clause795 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause22 P h hp v1 v0
  · exact clause120 P h hp v2 v3 v1 v4 v5

private theorem clause796 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause22 P h hp v2 v1
  · exact clause121 P h hp v3 v4 v2 v5 v6 v0

private theorem clause802 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause37 P h hp v5 v6 v0
  · exact clause44 P h hp v3 v2 v4 v5 v6 v7 v1

private theorem clause810 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause38 P h hp v2 v3
  · exact clause21 P h hp v1 v0

private theorem clause811 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause38 P h hp v5 v6
  · exact clause45 P h hp v3 v2 v4 v5 v6 v0 v7 v1

private theorem clause812 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause38 P h hp v5 v6
  · exact clause46 P h hp v3 v2 v4 v5 v6 v0 v7 v1

private theorem clause813 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause38 P h hp v3 v4
  · exact clause119 P h hp v1 v2 v5 v6 v0

private theorem clause814 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause38 P h hp v3 v4
  · exact clause120 P h hp v1 v2 v0 v5 v6

private theorem clause819 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause38 P h hp v2 v3
  · exact clause200 P h v0 v1 v3 v4 hp v5

private theorem clause820 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause39 P h hp v2 v3
  · exact clause21 P h hp v1 v0

private theorem clause821 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause39 P h hp v5 v6
  · exact clause47 P h hp v3 v2 v4 v5 v6 v0 v7 v1

private theorem clause822 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause39 P h hp v4 v5
  · exact clause48 P h hp v2 v1 v3 v4 v5 v0 v6

private theorem clause823 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause39 P h hp v5 v6
  · exact clause49 P h hp v3 v2 v4 v5 v6 v0 v7 v1

private theorem clause826 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause39 P h hp v4 v5
  · exact clause121 P h hp v2 v3 v1 v6 v7 v0

private theorem clause827 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause39 P h hp v4 v5
  · exact clause122 P h hp v2 v3 v1 v6 v7 v0

private theorem clause830 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause39 P h hp v1 v2
  · exact clause202 P h v0 v2 v3 hp

private theorem clause831 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause39 P h hp v1 v2
  · exact clause203 P h v0 v2 v3 hp

private theorem clause832 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause40 P h hp v3 v4 v0
  · exact clause21 P h hp v2 v1

private theorem clause833 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause40 P h hp v4 v5 v0
  · exact clause43 P h hp v3 v2 v4 v5 v6 v1

private theorem clause834 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause40 P h hp v4 v5 v0
  · exact clause50 P h hp v2 v1 v3 v4 v5 v6

private theorem clause837 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause40 P h hp v5 v6 v0
  · exact clause121 P h hp v3 v4 v2 v7 v8 v1

private theorem clause838 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause40 P h hp v5 v6 v0
  · exact clause122 P h hp v3 v4 v2 v7 v8 v1

private theorem clause839 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause40 P h hp v4 v5 v0
  · exact clause123 P h hp v2 v3 v1 v6 v7 v8

private theorem clause840 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause40 P h hp v5 v6 v0
  · exact clause124 P h hp v3 v4 v2 v7 v8 v9 v1

private theorem clause843 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause42 P h hp v3 v2 v4 v5 v6 v7 v1
  · exact clause41 P h hp v5 v6 v0

private theorem clause849 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause118 P h hp v3 v4 v2 v5 v6 v0
  · exact clause21 P h hp v2 v1

private theorem clause854 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause118 P h hp v4 v5 v2 v6 v7 v0
  · exact clause124 P h hp v3 v5 v2 v6 v7 v8 v1

private theorem clause856 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause201 P h v0 v3 v4 hp v5 v1
  · exact clause21 P h hp v2 v1

private theorem clause860 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause201 P h v0 v5 v7 hp v8 v1
  · exact clause121 P h hp v3 v4 v2 v6 v7 v0

private theorem clause862 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 2 3 6 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 5 0 7 = false) (v6 : P.lt 5 2 7 = true) (v7 : P.lt 5 3 7 = true) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause693 P h v0 v1 v2 v3 v4 hp v5 v6 v8 v9 v10 v11
  · exact clause21 P h hp v7 v5

private theorem clause868 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 2 3 6 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 2 6 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 2 7 = true) (v8 : P.lt 5 3 7 = false) (v9 : P.lt 6 0 2 = true) (v10 : P.lt 6 2 3 = true) (v11 : P.lt 7 3 4 = true) (v12 : P.lt 7 3 5 = true) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause693 P h v0 v1 v2 v3 v4 hp v6 v7 v9 v10 v13 v15
  · exact clause121 P h hp v11 v12 v8 v14 v15 v5

private theorem clause871 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause96 P h v0 hp v2
  · exact clause733 P h hp v0 v1

private theorem clause872 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 0 2 = true) (v7 : P.lt 6 2 3 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause679 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause97 P h v6 hp v9

private theorem clause873 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = false) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause680 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause97 P h v7 hp v10

private theorem clause874 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause696 P h hp v0 v1
  · exact clause97 P h v0 hp v2

private theorem clause875 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause697 P h hp v0 v1 v2 v4
  · exact clause97 P h v0 hp v3

private theorem clause876 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause698 P h v0 v1 hp v2 v3 v4 v5
  · exact clause97 P h v2 hp v4

private theorem clause877 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause699 P h hp v0 v1 v2 v4
  · exact clause97 P h v0 hp v3

private theorem clause880 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause703 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause97 P h v3 hp v5

private theorem clause888 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.lt 7 1 4 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 4 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause711 P h v0 v1 hp v2 v3 v4 v5 v6 v8 v9
  · exact clause97 P h v2 hp v7

private theorem clause897 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 2 = true) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 1 4 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause725 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12
  · exact clause97 P h v6 hp v10

private theorem clause905 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause734 P h v0 hp v1 v2 v3 v4 v5
  · exact clause733 P h hp v1 v3

private theorem clause906 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause735 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause733 P h hp v1 v4

private theorem clause930 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 5 2 7 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 7 1 4 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause759 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9
  · exact clause733 P h hp v4 v6

private theorem clause932 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = true) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 7 1 4 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause761 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause733 P h hp v6 v9

private theorem clause937 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 7 1 4 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause766 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause733 P h hp v7 v10

private theorem clause938 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 2 3 6 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 3 2 7 = true) (v7 : P.lt 3 6 7 = true) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 5 2 7 = false) (v10 : P.lt 6 0 2 = false) (v11 : P.lt 6 2 3 = false) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 0 6 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause767 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14 v15 v16 v17 v18
  · exact clause733 P h hp v10 v14

private theorem clause939 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 3 4 = false) (v3 : P.lt 2 3 5 = false) (v4 : P.lt 2 3 6 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 2 3 = true) (v10 : P.lt 7 1 4 = true) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause768 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause733 P h hp v8 v12

private theorem clause941 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 3 4 = true) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause770 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11
  · exact clause733 P h hp v5 v7

private theorem clause956 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause1 P h v0 hp v1
  · exact clause60 P h v2 v3 v4 v0 v5 hp

private theorem clause957 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause1 P h v0 hp v1
  · exact clause64 P h v2 v3 v4 v0 v5 hp

private theorem clause958 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause1 P h v0 hp v1
  · exact clause79 P h v2 v3 v4 hp

private theorem clause961 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause1 P h v0 hp v1
  · exact clause84 P h v2 v3 v4 hp

private theorem clause962 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause1 P h v0 hp v1
  · exact clause205 P h hp v3 v4 v2

private theorem clause963 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause62 P h v2 v3 v4 v0 v5 hp
  · exact clause0 P h v0 hp v1

private theorem clause965 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause66 P h v2 v3 v4 v0 v5 hp
  · exact clause0 P h v0 hp v1

private theorem clause966 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause66 P h v1 v3 v4 v0 v5 hp
  · exact clause84 P h v2 v4 v5 hp

private theorem clause968 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 6 0 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause67 P h v2 v4 v5 v6 v0 v7 v1 hp
  · exact clause79 P h v3 v6 v7 hp

private theorem clause969 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause77 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause205 P h hp v4 v6 v2

private theorem clause971 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause78 P h v2 v4 v5 hp
  · exact clause64 P h v1 v3 v4 v0 v5 hp

private theorem clause972 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause78 P h v0 v1 v2 hp
  · exact clause205 P h hp v1 v3 v0

private theorem clause974 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause80 P h v0 v1 v2 hp
  · exact clause81 P h v0 v1 v2 hp

private theorem clause976 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause82 P h v0 v1 v2 hp
  · exact clause83 P h v0 v1 v2 hp

private theorem clause977 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 6 7 = false) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause228 P h v1 v2 hp v3 v5 v6 v4
  · exact clause0 P h v0 hp v1

private theorem clause1012 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 7 1 4 = true) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause932 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause84 P h v3 v7 v8 hp

private theorem clause1015 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 7 1 4 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause937 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause84 P h v3 v8 v9 hp

private theorem clause1018 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 2 3 6 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = true) (v6 : P.lt 3 6 7 = true) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 5 2 7 = false) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 2 3 = false) (v11 : P.lt 7 1 4 = true) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 6 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 4 7 = -1) (v16 : P.sgn 4 6 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause938 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause84 P h v7 v12 v13 hp

private theorem clause1021 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 2 3 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 6 2 3 = true) (v9 : P.lt 7 1 4 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause939 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause84 P h v5 v10 v11 hp

private theorem clause1025 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 3 2 7 = true) : False := by
  cases hp : P.lt 3 6 7
  · exact clause9 P h v1 hp v3
  · exact clause10 P h v0 hp v2

private theorem clause1026 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 3 2 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause9 P h v0 hp v1
  · exact clause128 P h v2 v3 v4 hp

private theorem clause1031 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 3 2 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause9 P h v0 hp v1
  · exact clause219 P h hp v3 v4 v2

private theorem clause1047 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v2 v3 v4 hp
  · exact clause10 P h v0 hp v1

private theorem clause1048 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v3 v4 v6 hp
  · exact clause151 P h v2 v5 v6 v0 v4 v1 hp

private theorem clause1049 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v2 v3 v5 hp
  · exact clause152 P h v1 v4 v5 v0 v3 hp

private theorem clause1050 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v2 v4 v6 hp
  · exact clause156 P h v1 v3 v5 v6 v0 v4 hp

private theorem clause1051 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v2 v4 v6 hp
  · exact clause157 P h v1 v3 v5 v6 v0 v4 hp

private theorem clause1052 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 6 7 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v3 v5 v6 hp
  · exact clause227 P h v0 v1 hp v2 v4 v6 v3 v7

private theorem clause1053 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v2 v5 v6 hp
  · exact clause257 P h v0 hp v1 v5 v7 v3 v8 v4

private theorem clause1054 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v2 v4 v5 hp
  · exact clause258 P h v0 hp v1 v4 v6 v3 v7

private theorem clause1055 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 6 7 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v3 v6 v7 hp
  · exact clause434 P h v0 v1 hp v2 v4 v5 v7 v8

private theorem clause1057 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 4 6 7 = false) (v6 : P.lt 5 2 7 = true) (v7 : P.lt 6 0 3 = false) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v7 v12 v13 hp
  · exact clause695 P h v0 v1 v2 hp v3 v4 v5 v6 v8 v9 v10 v11 v13 v14 v15 v16

private theorem clause1063 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 2 3 6 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = true) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 0 3 = false) (v10 : P.lt 6 2 3 = false) (v11 : P.lt 7 1 4 = true) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 6 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 3 6 = 1) (v17 : P.sgn 4 7 = -1) (v18 : P.sgn 4 6 = 1) (v19 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause127 P h v9 v14 v16 hp
  · exact clause1018 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v10 v11 v12 v13 v15 v17 v18 v19

private theorem clause1064 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause216 P h hp v3 v4 v2
  · exact clause8 P h v0 hp v1

private theorem clause1065 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause216 P h hp v3 v4 v2
  · exact clause10 P h v0 hp v1

private theorem clause1066 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 6 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause216 P h hp v5 v6 v3
  · exact clause226 P h v0 v1 hp v2 v5 v6 v3 v7 v4

private theorem clause1075 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause217 P h hp v3 v4 v2
  · exact clause8 P h v0 hp v1

private theorem clause1087 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v3 v4 v2
  · exact clause8 P h v0 hp v1

private theorem clause1088 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v3 v4 v2
  · exact clause10 P h v0 hp v1

private theorem clause1089 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v1 v3 v0
  · exact clause128 P h v0 v2 v3 hp

private theorem clause1090 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v4 v6 v2
  · exact clause248 P h v1 v0 hp v5 v7 v3

private theorem clause1091 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v5 v7 v3
  · exact clause249 P h v1 v0 v2 hp v6 v8 v4

private theorem clause1092 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v4 v6 v3
  · exact clause250 P h v1 v0 v2 hp v5 v7

private theorem clause1093 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v4 v6 v2
  · exact clause256 P h v0 hp v1 v5 v7 v3 v8

private theorem clause1094 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 6 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 2 3 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v5 v7 v3
  · exact clause434 P h v0 v1 hp v2 v4 v6 v7 v8

private theorem clause1100 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v6 v9 v2
  · exact clause840 P h v0 hp v1 v2 v3 v4 v5 v7 v8 v9

private theorem clause1101 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause218 P h hp v5 v8 v2
  · exact clause854 P h v0 hp v1 v2 v3 v4 v6 v7 v8

private theorem clause1102 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 4 6 7 = true) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause442 P h v0 v1 v3 hp v5 v6 v7 v8 v9
  · exact clause10 P h v2 hp v4

private theorem clause1109 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 4 6 7 = true) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 3 7 = false) (v8 : P.lt 7 3 5 = true) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause442 P h v0 v1 v2 hp v4 v5 v9 v11 v12
  · exact clause249 P h v6 v3 v7 hp v10 v13 v8

private theorem clause1120 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause880 P h v0 v1 hp v3 v4 v5 v6
  · exact clause8 P h v1 hp v2

private theorem clause1121 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 5 7 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause880 P h v0 v2 hp v4 v5 v6 v7
  · exact clause10 P h v1 hp v3

private theorem clause1122 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause880 P h v0 v1 hp v2 v4 v5 v7
  · exact clause128 P h v3 v6 v7 hp

private theorem clause1139 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 6 0 4 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause133 P h hp v3 v4 v0
  · exact clause29 P h v1 hp v2

private theorem clause1141 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 6 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause133 P h hp v5 v6 v2
  · exact clause173 P h v0 v1 hp v4 v7 v3

private theorem clause1156 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause133 P h hp v10 v11 v1
  · exact clause941 P h v0 v2 v3 v4 v5 v6 hp v7 v8 v9 v11 v12

private theorem clause1161 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 6 0 4 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v2 v3
  · exact clause29 P h v0 hp v1

private theorem clause1162 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v5 v6
  · exact clause143 P h hp v2 v1 v3 v5 v6 v0 v4

private theorem clause1163 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v4 v5
  · exact clause144 P h hp v2 v1 v4 v5 v0 v3

private theorem clause1164 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v5 v6
  · exact clause146 P h hp v2 v1 v3 v5 v6 v0 v4

private theorem clause1165 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v6 v7
  · exact clause147 P h hp v3 v2 v4 v6 v7 v0 v5 v1

private theorem clause1166 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v5 v6
  · exact clause149 P h hp v3 v2 v5 v6 v0 v4 v1

private theorem clause1167 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v3 v4
  · exact clause169 P h v0 v1 hp v2 v5

private theorem clause1168 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v4 v5
  · exact clause173 P h v0 v1 hp v3 v6 v2

private theorem clause1169 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 6 0 4 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v5 v6
  · exact clause176 P h v0 v2 hp v3 v4 v8 v7 v1

private theorem clause1170 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 6 0 4 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v6 v7
  · exact clause177 P h v0 v3 hp v4 v5 v9 v1 v8 v2

private theorem clause1171 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v4 v5
  · exact clause178 P h v0 hp v2 v3 v7 v6 v1

private theorem clause1172 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v5 v6
  · exact clause179 P h v0 hp v3 v4 v8 v1 v7 v2

private theorem clause1173 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v1 v2
  · exact clause233 P h v0 v2 v3 hp

private theorem clause1174 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause134 P h hp v9 v10
  · exact clause580 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v11

private theorem clause1175 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 6 0 4 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause135 P h hp v2 v3
  · exact clause29 P h v0 hp v1

private theorem clause1177 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause135 P h hp v4 v5
  · exact clause173 P h v0 v1 hp v3 v6 v2

private theorem clause1192 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause135 P h hp v9 v10
  · exact clause941 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v10 v11

private theorem clause1197 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 6 0 4 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause136 P h hp v3 v4 v0
  · exact clause29 P h v1 hp v2

private theorem clause1198 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause136 P h hp v5 v6 v0
  · exact clause145 P h hp v3 v2 v5 v6 v4 v1

private theorem clause1199 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause136 P h hp v5 v6 v0
  · exact clause148 P h hp v2 v1 v3 v5 v6 v4

private theorem clause1201 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 6 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause136 P h hp v5 v6 v2
  · exact clause173 P h v0 v1 hp v4 v7 v3

private theorem clause1203 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause136 P h hp v7 v8 v1
  · exact clause177 P h v0 v4 hp v5 v6 v10 v2 v9 v3

private theorem clause1205 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause136 P h hp v6 v7 v1
  · exact clause179 P h v0 hp v4 v5 v9 v2 v8 v3

private theorem clause1206 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause136 P h hp v1 v2 v0
  · exact clause233 P h v0 v2 v3 hp

private theorem clause1209 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause138 P h hp v3 v2 v4 v6 v7 v5 v1
  · exact clause137 P h hp v6 v7 v0

private theorem clause1213 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause139 P h hp v3 v0 v4 v6 v7 v5
  · exact clause29 P h v1 hp v2

private theorem clause1215 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause139 P h hp v4 v3 v5 v8 v9 v7
  · exact clause173 P h v0 v1 hp v6 v10 v2

private theorem clause1219 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 3 7 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 7 3 4 = false) (v8 : P.lt 7 3 5 = true) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = -1) (v14 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause139 P h hp v7 v5 v8 v12 v13 v11
  · exact clause941 P h v0 v1 v2 v3 v4 v6 hp v9 v10 v11 v13 v14

private theorem clause1221 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause140 P h hp v3 v0 v5 v6 v4
  · exact clause29 P h v1 hp v2

private theorem clause1223 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause140 P h hp v4 v3 v7 v8 v6
  · exact clause173 P h v0 v1 hp v5 v9 v2

private theorem clause1227 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 7 3 4 = false) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause140 P h hp v7 v5 v11 v12 v10
  · exact clause941 P h v0 v1 v2 v3 v4 v6 hp v8 v9 v10 v12 v13

private theorem clause1229 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause141 P h hp v3 v0 v4 v6 v7 v5
  · exact clause29 P h v1 hp v2

private theorem clause1230 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause141 P h hp v2 v1 v3 v5 v6 v4
  · exact clause137 P h hp v5 v6 v0

private theorem clause1232 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause141 P h hp v4 v3 v5 v8 v9 v7
  · exact clause173 P h v0 v1 hp v6 v10 v2

private theorem clause1236 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause142 P h hp v3 v2 v4 v6 v7 v5 v1
  · exact clause137 P h hp v6 v7 v0

private theorem clause1240 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause168 P h v0 v1 v4 hp v5 v6 v2
  · exact clause29 P h v3 hp v4

private theorem clause1259 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause170 P h v0 v1 v3 hp v4 v5
  · exact clause29 P h v2 hp v3

private theorem clause1264 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 0 6 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause171 P h v0 v1 hp v4 v7 v3
  · exact clause137 P h hp v5 v6 v2

private theorem clause1267 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause171 P h v0 v1 hp v5 v7 v2
  · exact clause178 P h v1 hp v4 v5 v7 v6 v3

private theorem clause1269 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause172 P h v0 v1 hp v4 v5
  · exact clause29 P h v2 hp v3

private theorem clause1270 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause172 P h v0 v1 hp v3 v6
  · exact clause137 P h hp v4 v5 v2

private theorem clause1273 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause172 P h v0 v1 hp v5 v7
  · exact clause179 P h v1 hp v4 v5 v7 v2 v6 v3

private theorem clause1274 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause174 P h v0 v3 hp v4 v5 v7 v6 v1
  · exact clause29 P h v2 hp v3

private theorem clause1282 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = false) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause175 P h v0 v4 hp v5 v6 v8 v1 v7 v2
  · exact clause29 P h v3 hp v4

private theorem clause1284 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 2 7 = true) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause689 P h hp v1 v5 v9
  · exact clause862 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause1288 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 5 0 7 = false) (v6 : P.lt 5 2 7 = true) (v7 : P.lt 5 3 7 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.lt 7 3 4 = true) (v11 : P.lt 7 3 5 = true) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause689 P h hp v1 v6 v12
  · exact clause868 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause1293 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 1 4 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause872 P h hp v1 v2 v3 v5 v6 v7 v8 v9 v12 v14
  · exact clause897 P h v0 hp v2 v3 v4 v5 v7 v9 v10 v11 v12 v13 v14

private theorem clause1296 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 2 7 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = -1) (v12 : P.sgn 1 4 = 1) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause873 P h hp v1 v2 v3 v4 v5 v7 v8 v9 v10 v13 v15
  · exact clause897 P h v0 hp v2 v3 v6 v7 v8 v10 v11 v12 v13 v14 v15

private theorem clause1318 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 5 2 7 = false) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 7 1 4 = true) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause1015 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause1012 P h v0 v1 hp v2 v3 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause1319 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 2 7 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 2 3 = true) (v8 : P.lt 7 1 4 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause1021 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause1012 P h v0 v1 hp v4 v5 v6 v8 v9 v10 v11 v12 v13 v14

private theorem clause1334 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 3 2 7 = true) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 2 7 = false) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 6 0 3 = false) (v9 : P.lt 6 2 3 = false) (v10 : P.lt 7 1 4 = true) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause1063 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
  · exact clause1012 P h v0 v1 hp v5 v6 v7 v10 v11 v12 v14 v16 v17 v18

private theorem clause1358 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 6 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 7 1 4 = true) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 1 4 = -1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause930 P h v0 v4 v7 hp v8 v9 v11 v14 v15 v16
  · exact clause694 P h v1 v2 v3 v5 v6 hp v10 v12 v13 v14 v15 v16

private theorem clause1360 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 6 = false) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 6 = 1) (v15 : P.sgn 1 4 = -1) (v16 : P.sgn 2 6 = 1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 3 6 = 1) (v19 : P.sgn 4 7 = -1) (v20 : P.sgn 4 6 = 1) (v21 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause930 P h v0 v5 v8 hp v9 v12 v14 v19 v20 v21
  · exact clause1057 P h v1 v2 v3 v4 v6 v7 hp v10 v11 v13 v15 v16 v17 v18 v19 v20 v21

private theorem clause1362 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 0 2 = true) (v7 : P.lt 6 2 3 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 1 4 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause1293 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause1284 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v11 v12

private theorem clause1364 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 3 7 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.lt 7 3 4 = true) (v11 : P.lt 7 3 5 = true) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 6 = -1) (v14 : P.sgn 1 4 = 1) (v15 : P.sgn 2 6 = -1) (v16 : P.sgn 3 7 = -1) (v17 : P.sgn 3 5 = 1) (v18 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause1296 P h v0 v1 v2 v3 v4 v5 v6 hp v8 v9 v12 v13 v14 v15 v17 v18
  · exact clause1288 P h v0 v1 v2 v3 v4 v6 hp v7 v8 v9 v10 v11 v15 v16 v17

private theorem clause1365 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 6 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 4 6 7 = false) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 3 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 7 1 4 = true) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 1 4 = -1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause1318 P h v0 v1 v6 hp v7 v8 v9 v11 v12 v15 v16 v17 v18
  · exact clause694 P h v1 v2 v3 v4 v5 hp v10 v13 v14 v16 v17 v18

private theorem clause1367 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 6 = false) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 5 3 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 4 7 = -1) (v22 : P.sgn 4 6 = 1) (v23 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause1318 P h v0 v1 v7 hp v8 v9 v12 v14 v15 v19 v21 v22 v23
  · exact clause1057 P h v1 v2 v3 v4 v5 v6 hp v10 v11 v13 v16 v17 v18 v20 v21 v22 v23

private theorem clause1370 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 6 = false) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 1 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 4 7 = -1) (v22 : P.sgn 4 6 = 1) (v23 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause1319 P h v0 v1 v2 v4 v8 hp v9 v11 v12 v14 v15 v19 v21 v22 v23
  · exact clause1057 P h v1 v2 v3 v5 v6 v7 hp v10 v11 v13 v16 v17 v18 v20 v21 v22 v23

private theorem clause1374 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 3 2 7 = true) (v5 : P.lt 4 0 1 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 6 2 3 = false) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 4 7 = -1) (v22 : P.sgn 4 6 = 1) (v23 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause1334 P h v0 v1 v2 v3 v4 v8 hp v9 v10 v11 v12 v14 v15 v18 v19 v20 v21 v22 v23
  · exact clause694 P h v1 v2 v5 v6 v7 hp v13 v16 v17 v21 v22 v23

private theorem clause1376 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 7 1 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 4 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause564 P h hp v0 v1 v2 v3 v4 v5 v7
  · exact clause652 P h hp v1 v3 v4 v5 v6

private theorem clause1378 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause650 P h hp v1 v3 v4
  · exact clause651 P h hp v0 v1 v2 v3 v4

private theorem clause1380 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 7 1 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause664 P h hp v0 v1 v2 v4 v5 v6 v7
  · exact clause551 P h hp v0 v2 v3 v4 v5 v7

private theorem clause1383 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 4 6 7 = false) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 3 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 7 1 4 = true) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 1 4 = -1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause1358 P h hp v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v12 v13 v14 v16 v17 v18
  · exact clause1365 P h hp v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18

private theorem clause1386 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 6 2 3 = false) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 4 7 = -1) (v22 : P.sgn 4 6 = 1) (v23 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause1358 P h hp v0 v1 v4 v5 v6 v7 v8 v9 v12 v13 v15 v16 v17 v21 v22 v23
  · exact clause1374 P h hp v0 v1 v2 v3 v4 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23

private theorem clause1390 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 5 3 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 4 7 = -1) (v22 : P.sgn 4 6 = 1) (v23 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause1360 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v15 v16 v17 v18 v20 v21 v22 v23
  · exact clause1367 P h hp v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23

private theorem clause1391 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 7 1 4 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 4 7 = -1) (v22 : P.sgn 4 6 = 1) (v23 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause1360 P h hp v0 v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15 v16 v17 v18 v20 v21 v22 v23
  · exact clause1370 P h hp v0 v1 v2 v3 v4 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23

private theorem clause1394 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause28 P h v3 hp v4
  · exact clause386 P h v0 v1 v2 v3 hp v5

private theorem clause1395 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause28 P h v2 hp v3
  · exact clause394 P h v0 v1 v3 hp v4 v5

private theorem clause1396 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause28 P h v5 hp v6
  · exact clause579 P h v0 v1 v2 v3 v4 hp v7 v8 v9 v10

private theorem clause1399 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 6 7 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause28 P h v3 hp v4
  · exact clause1094 P h v0 v1 v2 v4 hp v5 v6 v7 v8

private theorem clause1413 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause388 P h v1 v2 v3 hp v5
  · exact clause394 P h v0 v2 v4 hp v6 v7

private theorem clause1427 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 2 7 = false) (v5 : P.lt 5 0 7 = false) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 1 4 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause388 P h v3 v4 v7 hp v11
  · exact clause1362 P h v0 v1 v2 v3 v5 v6 v7 hp v8 v9 v10 v11 v12 v13

private theorem clause1429 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = false) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 3 7 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 7 3 4 = true) (v10 : P.lt 7 3 5 = true) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = -1) (v13 : P.sgn 1 4 = 1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 7 = -1) (v16 : P.sgn 3 5 = 1) (v17 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause388 P h v3 v5 v8 hp v14
  · exact clause1364 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14 v15 v16 v17

private theorem clause1430 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 6 0 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause585 P h v0 v1 v2 v3 v4 v5 hp v8 v9 v10 v13 v14
  · exact clause1055 P h v0 v1 v6 v7 hp v10 v11 v12 v14

private theorem clause1435 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 6 7 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause906 P h v2 v4 v5 hp v6 v7 v9
  · exact clause1055 P h v0 v1 v3 v5 hp v7 v8 v9 v10

private theorem clause1437 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause906 P h v1 v5 v6 hp v8 v10 v12
  · exact clause1174 P h v0 v1 v2 v3 v4 hp v7 v9 v10 v11 v12 v13

private theorem clause1444 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 5 3 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 7 1 4 = true) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 0 6 = 1) (v15 : P.sgn 1 4 = -1) (v16 : P.sgn 2 6 = 1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 6 = 1) (v20 : P.sgn 4 7 = -1) (v21 : P.sgn 4 6 = 1) (v22 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause906 P h v2 v9 v10 hp v14 v16 v19
  · exact clause1390 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause1445 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 7 1 4 = true) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 0 6 = 1) (v15 : P.sgn 1 4 = -1) (v16 : P.sgn 2 6 = 1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 6 = 1) (v20 : P.sgn 4 7 = -1) (v21 : P.sgn 4 6 = 1) (v22 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause906 P h v2 v9 v10 hp v14 v16 v19
  · exact clause1391 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause1450 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.lt 7 1 4 = true) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 0 6 = 1) (v15 : P.sgn 1 4 = -1) (v16 : P.sgn 2 6 = 1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 6 = 1) (v20 : P.sgn 4 7 = -1) (v21 : P.sgn 4 6 = 1) (v22 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause1386 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
  · exact clause1055 P h v0 v1 v7 v10 hp v16 v17 v19 v21

private theorem clause1452 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 4 6 7 = false) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 3 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 1 4 = -1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 1 4
  · exact clause649 P h v2 hp v12 v14
  · exact clause1383 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v15 v16 v17 v18

private theorem clause1455 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 6 7 = false) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 5 3 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 6 = 1) (v14 : P.sgn 1 4 = -1) (v15 : P.sgn 2 6 = 1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 3 5 = -1) (v18 : P.sgn 3 6 = 1) (v19 : P.sgn 4 7 = -1) (v20 : P.sgn 4 6 = 1) (v21 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 1 4
  · exact clause649 P h v3 hp v14 v16
  · exact clause1444 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause1456 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 6 = 1) (v14 : P.sgn 1 4 = -1) (v15 : P.sgn 2 6 = 1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 3 5 = -1) (v18 : P.sgn 3 6 = 1) (v19 : P.sgn 4 7 = -1) (v20 : P.sgn 4 6 = 1) (v21 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 1 4
  · exact clause649 P h v4 hp v14 v16
  · exact clause1445 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause1458 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 6 7 = false) (v8 : P.lt 5 0 7 = true) (v9 : P.lt 6 0 2 = false) (v10 : P.lt 6 0 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 6 = 1) (v14 : P.sgn 1 4 = -1) (v15 : P.sgn 2 6 = 1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 3 5 = -1) (v18 : P.sgn 3 6 = 1) (v19 : P.sgn 4 7 = -1) (v20 : P.sgn 4 6 = 1) (v21 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 1 4
  · exact clause649 P h v4 hp v14 v16
  · exact clause1450 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause1459 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 4 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 1 4
  · exact clause888 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9
  · exact clause641 P h v4 hp v8

private theorem clause1474 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 4 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 1 4
  · exact clause1376 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause565 P h v0 v1 v2 hp v3 v4 v6

private theorem clause1475 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 7 1 4
  · exact clause1380 P h v0 v1 v2 hp v4 v5 v6 v7
  · exact clause641 P h v3 hp v6

private theorem clause1479 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause188 P h v0 v3 v4 v5 hp v2
  · exact clause16 P h v1 hp v2

private theorem clause1484 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause588 P h hp v2 v3 v4 v5
  · exact clause16 P h v0 hp v1

private theorem clause1487 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause588 P h hp v2 v3 v6 v7
  · exact clause1054 P h v0 hp v1 v2 v4 v5 v6 v8

private theorem clause1496 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause589 P h v0 v1 v3 hp v4 v5 v6
  · exact clause16 P h v2 hp v3

private theorem clause1512 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause591 P h hp v2 v3 v4
  · exact clause16 P h v0 hp v1

private theorem clause1513 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 4 0 1 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause591 P h hp v6 v7 v8
  · exact clause566 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause1515 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause591 P h hp v6 v7 v8
  · exact clause1053 P h v0 hp v1 v2 v3 v4 v5 v6 v8

private theorem clause1517 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause591 P h hp v8 v9 v10
  · exact clause1102 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v9

private theorem clause1521 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 0 7 = false) (v6 : P.lt 5 3 7 = false) (v7 : P.lt 7 3 5 = true) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause591 P h hp v11 v12 v13
  · exact clause1109 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v12 v13

private theorem clause1530 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = 1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause620 P h hp v2 v3 v4
  · exact clause16 P h v0 hp v1

private theorem clause1531 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 0 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 4 6 = 1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause620 P h hp v4 v5 v6
  · exact clause618 P h v0 v1 hp v2 v3 v4 v5

private theorem clause1533 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause620 P h hp v6 v7 v8
  · exact clause1053 P h v0 hp v1 v2 v3 v4 v5 v6 v8

private theorem clause1537 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause977 P h v0 v1 v2 hp v4 v5 v6
  · exact clause16 P h v2 hp v3

private theorem clause1586 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1052 P h v0 v1 hp v3 v4 v5 v6 v7
  · exact clause16 P h v1 hp v2

private theorem clause1588 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 6 0 4 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1066 P h v0 v1 hp v3 v4 v5 v6 v7
  · exact clause16 P h v1 hp v2

private theorem clause1597 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1399 P h v0 v1 hp v4 v5 v6 v7 v8 v9
  · exact clause16 P h v2 hp v3

private theorem clause1600 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = 1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1399 P h v0 v1 hp v3 v4 v6 v7 v9 v11
  · exact clause1093 P h v2 hp v4 v5 v6 v8 v9 v10 v12

private theorem clause1606 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1430 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause621 P h hp v12 v13 v14

private theorem clause1617 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1435 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v10
  · exact clause621 P h hp v9 v10 v11

private theorem clause1622 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 1 4 = -1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 4 7 = -1) (v16 : P.sgn 4 6 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1452 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause621 P h hp v15 v16 v17

private theorem clause1624 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 3 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 0 3 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 1 4 = -1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 4 7 = -1) (v19 : P.sgn 4 6 = 1) (v20 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1455 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
  · exact clause621 P h hp v18 v19 v20

private theorem clause1626 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 0 3 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 1 4 = -1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 4 7 = -1) (v19 : P.sgn 4 6 = 1) (v20 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1456 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
  · exact clause621 P h hp v18 v19 v20

private theorem clause1630 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 0 3 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 1 4 = -1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 4 7 = -1) (v19 : P.sgn 4 6 = 1) (v20 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause1458 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
  · exact clause621 P h hp v18 v19 v20

private theorem clause1635 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.sgn 0 4 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v1 hp
  · exact clause158 P h v1 hp v0

private theorem clause1636 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.sgn 0 4 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v3 hp
  · exact clause419 P h v0 v1 v2 hp

private theorem clause1640 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 2 7 = false) (v5 : P.lt 4 0 1 = true) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 3 7 = true) (v8 : P.lt 6 0 2 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause1427 P h v0 v1 v2 v3 v4 v6 v7 v8 v10 v11 hp v12 v13 v14
  · exact clause542 P h v0 v5 v9 hp

private theorem clause1642 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 2 7 = false) (v6 : P.lt 4 0 1 = true) (v7 : P.lt 5 0 7 = false) (v8 : P.lt 5 3 7 = false) (v9 : P.lt 6 0 2 = true) (v10 : P.lt 7 3 4 = true) (v11 : P.lt 7 3 5 = true) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 0 6 = -1) (v15 : P.sgn 2 6 = -1) (v16 : P.sgn 3 7 = -1) (v17 : P.sgn 3 5 = 1) (v18 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause1429 P h v0 v1 v2 v3 v4 v5 v7 v8 v9 v10 v11 v13 v14 hp v15 v16 v17 v18
  · exact clause542 P h v0 v6 v12 hp

private theorem clause1643 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 4 = false) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause1459 P h v1 v2 v3 v4 v5 v7 hp v8 v9 v10
  · exact clause542 P h v0 v1 v6 hp

private theorem clause1654 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause1474 P h v0 v1 v2 v3 hp v4 v5
  · exact clause542 P h v0 v1 v3 hp

private theorem clause1656 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 0 7 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v3 hp
  · exact clause547 P h v0 v1 v2 v3 hp v4

private theorem clause1657 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 0 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause160 P h v2 hp v1
  · exact clause548 P h v0 v1 v2 hp

private theorem clause1658 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 0 4 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v2 hp
  · exact clause563 P h v0 v1 hp

private theorem clause1659 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 0 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause160 P h v2 hp v1
  · exact clause563 P h v0 v1 hp

private theorem clause1662 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 0 7 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v3 hp
  · exact clause567 P h v0 v1 v2 v3 hp v4

private theorem clause1670 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v7 hp
  · exact clause1156 P h v0 v1 v2 v3 v4 v5 v6 v8 hp v9 v10 v11 v12

private theorem clause1678 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v6 hp
  · exact clause1192 P h v0 v1 v2 v3 v4 v5 v7 hp v8 v9 v10 v11

private theorem clause1682 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 3 7 = false) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 7 3 4 = false) (v8 : P.lt 7 3 5 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = -1) (v14 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v9 hp
  · exact clause1219 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 hp v11 v12 v13 v14

private theorem clause1686 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 7 3 4 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v8 hp
  · exact clause1227 P h v0 v1 v2 v3 v4 v5 v6 v7 v9 hp v10 v11 v12 v13

private theorem clause1694 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v7 hp
  · exact clause1396 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9

private theorem clause1701 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 2 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v7 hp
  · exact clause1437 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12

private theorem clause1705 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v4 hp
  · exact clause1475 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause1707 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v7 hp
  · exact clause1606 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13

private theorem clause1710 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v8 hp
  · exact clause1622 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16

private theorem clause1711 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 5 3 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 0 3 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 3 6 = 1) (v17 : P.sgn 4 7 = -1) (v18 : P.sgn 4 6 = 1) (v19 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v10 hp
  · exact clause1624 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v16 v17 v18 v19

private theorem clause1712 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 0 3 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 3 6 = 1) (v17 : P.sgn 4 7 = -1) (v18 : P.sgn 4 6 = 1) (v19 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v10 hp
  · exact clause1626 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v16 v17 v18 v19

private theorem clause1714 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 2 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 0 7 = true) (v8 : P.lt 6 0 2 = false) (v9 : P.lt 6 0 3 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 3 6 = 1) (v17 : P.sgn 4 7 = -1) (v18 : P.sgn 4 6 = 1) (v19 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause159 P h v10 hp
  · exact clause1630 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v16 v17 v18 v19

private theorem clause1717 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v4
  · exact clause387 P h v0 v1 hp v2 v3

private theorem clause1719 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v2
  · exact clause1026 P h v0 hp v1 v2 v3

private theorem clause1724 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v3
  · exact clause1031 P h v0 hp v1 v2 v4

private theorem clause1746 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v8
  · exact clause1670 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause1750 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v7
  · exact clause1678 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause1754 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 7 3 4 = false) (v7 : P.lt 7 3 5 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v10
  · exact clause1682 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause1758 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 7 3 4 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v9
  · exact clause1686 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause1762 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v8
  · exact clause1694 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v9

private theorem clause1767 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v9
  · exact clause1701 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v10 v11 v12

private theorem clause1772 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v8
  · exact clause1707 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause1774 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 6 0 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause391 P h hp v13
  · exact clause1714 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18

private theorem clause1776 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause393 P h v0 hp v1 v2 v3
  · exact clause648 P h hp v2

private theorem clause1777 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1064 P h v0 hp v1 v2 v4
  · exact clause648 P h hp v3

private theorem clause1779 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1075 P h v0 hp v1 v2 v4
  · exact clause648 P h hp v3

private theorem clause1780 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1087 P h v1 hp v3 v4 v6
  · exact clause387 P h v0 v1 hp v2 v5

private theorem clause1785 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1120 P h v0 v1 hp v2 v3 v4 v6
  · exact clause648 P h hp v5

private theorem clause1786 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1394 P h v0 v1 hp v2 v3 v4
  · exact clause648 P h hp v5

private theorem clause1796 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1395 P h v0 hp v1 v2 v3 v4
  · exact clause648 P h hp v3

private theorem clause1797 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1413 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause648 P h hp v5

private theorem clause1807 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = false) (v5 : P.lt 4 0 1 = true) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 3 7 = true) (v8 : P.lt 6 0 2 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1640 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause1025 P h v2 v3 v4 hp

private theorem clause1809 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 1 = true) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 3 7 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 7 3 4 = true) (v10 : P.lt 7 3 5 = true) (v11 : P.sgn 0 4 = 1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 6 = -1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 7 = -1) (v16 : P.sgn 3 5 = 1) (v17 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1642 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause648 P h hp v15

private theorem clause1818 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1705 P h v0 hp v1 v2 v3 v4 v5
  · exact clause648 P h hp v4

private theorem clause1851 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = false) (v5 : P.lt 4 0 1 = true) (v6 : P.lt 4 0 7 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1517 P h v0 v1 v2 v3 v4 hp v8 v9 v10 v11 v12
  · exact clause1513 P h v0 v1 v5 v6 hp v7 v10 v11 v12

private theorem clause1854 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 1 = true) (v5 : P.lt 4 0 7 = true) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 3 7 = false) (v8 : P.lt 7 3 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1521 P h v0 v1 v2 v3 hp v6 v7 v8 v10 v11 v12 v13 v14 v15
  · exact clause1513 P h v0 v1 v4 v5 hp v9 v13 v14 v15

private theorem clause1861 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 0 6 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1636 P h v2 v3 hp v6
  · exact clause1762 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9

private theorem clause1869 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = false) (v3 : P.lt 3 2 6 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1746 P h v1 v2 v3 v4 hp v5 v7 v8 v10 v11 v12 v14
  · exact clause1762 P h v0 v3 v4 hp v5 v6 v7 v9 v10 v13

private theorem clause1870 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1750 P h v1 v2 v3 hp v4 v6 v7 v9 v10 v11 v13
  · exact clause1762 P h v0 v2 v3 hp v4 v5 v6 v8 v9 v12

private theorem clause1871 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = true) (v7 : P.lt 7 3 4 = false) (v8 : P.lt 7 3 5 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 6 = -1) (v15 : P.sgn 4 7 = -1) (v16 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1754 P h v1 v2 v3 hp v4 v5 v7 v8 v9 v10 v12 v13 v14 v16
  · exact clause1762 P h v0 v2 v3 hp v5 v6 v9 v11 v12 v15

private theorem clause1872 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = true) (v7 : P.lt 7 3 4 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = -1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1758 P h v1 v2 v3 hp v4 v5 v7 v8 v9 v11 v12 v13 v15
  · exact clause1762 P h v0 v2 v3 hp v5 v6 v8 v10 v11 v14

private theorem clause1873 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 6 0 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1767 P h v0 v2 v3 hp v7 v8 v9 v11 v12 v13 v14 v15 v16
  · exact clause1711 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18

private theorem clause1874 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 6 0 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1767 P h v0 v2 v4 hp v7 v8 v9 v11 v12 v13 v14 v15 v16
  · exact clause1712 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18

private theorem clause1875 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 6 0 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1772 P h v0 v1 v2 v3 hp v8 v9 v12 v13 v15 v16 v17 v18
  · exact clause1710 P h v0 v1 v3 v4 hp v5 v6 v7 v9 v10 v11 v12 v13 v14 v16 v17 v18

private theorem clause1876 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 0 7 = false) (v6 : P.lt 5 0 7 = true) (v7 : P.lt 6 0 2 = false) (v8 : P.lt 6 0 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 7 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1772 P h v0 v1 v2 v4 hp v8 v9 v12 v13 v15 v16 v17 v18
  · exact clause1774 P h v0 v1 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18

private theorem clause1877 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1656 P h v0 hp v1 v2 v3
  · exact clause1635 P h hp v2

private theorem clause1878 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1657 P h v0 hp v1
  · exact clause559 P h v0 hp v1

private theorem clause1879 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.sgn 0 4 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1658 P h v0 hp v1
  · exact clause1635 P h hp v1

private theorem clause1880 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1659 P h v0 hp v3
  · exact clause541 P h v0 hp v1 v2 v3 v4

private theorem clause1881 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1659 P h v0 hp v3
  · exact clause1378 P h hp v1 v2 v4 v5

private theorem clause1882 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1659 P h v0 hp v5
  · exact clause1643 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause1884 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 7 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1659 P h v0 hp v2
  · exact clause1654 P h v0 hp v1 v2 v3 v4

private theorem clause1886 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = false) (v5 : P.lt 5 0 7 = false) (v6 : P.lt 5 3 7 = true) (v7 : P.lt 6 0 2 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1659 P h v0 hp v8
  · exact clause1807 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause1888 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 5 0 7 = false) (v6 : P.lt 5 3 7 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 7 3 4 = true) (v9 : P.lt 7 3 5 = true) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = -1) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 3 5 = 1) (v16 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1659 P h v0 hp v10
  · exact clause1809 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause1920 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 3 5 7 = false) (v5 : P.lt 4 0 7 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1659 P h v0 hp v6
  · exact clause1851 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11

private theorem clause1922 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 7 = true) (v5 : P.lt 5 0 7 = false) (v6 : P.lt 5 3 7 = false) (v7 : P.lt 7 3 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1659 P h v0 hp v8
  · exact clause1854 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause1926 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1662 P h v0 hp v1 v2 v3
  · exact clause1635 P h hp v2

private theorem clause1927 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1818 P h v0 hp v1 v2 v3 v4
  · exact clause1635 P h hp v2

private theorem clause1929 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1861 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause1635 P h hp v5

private theorem clause1936 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 5 6 = false) (v3 : P.lt 3 2 6 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1869 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause1635 P h hp v6

private theorem clause1937 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1870 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause1635 P h hp v5

private theorem clause1938 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.lt 7 3 4 = false) (v7 : P.lt 7 3 5 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = -1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1871 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause1635 P h hp v8

private theorem clause1939 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.lt 7 3 4 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1872 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause1635 P h hp v7

private theorem clause1940 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 0 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 4 7 = -1) (v16 : P.sgn 4 6 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1873 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause1635 P h hp v8

private theorem clause1941 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 0 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 4 7 = -1) (v16 : P.sgn 4 6 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1874 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause1635 P h hp v8

private theorem clause1942 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 0 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 4 7 = -1) (v16 : P.sgn 4 6 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1875 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause1635 P h hp v8

private theorem clause1943 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 6 = true) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 5 0 7 = true) (v6 : P.lt 6 0 2 = false) (v7 : P.lt 6 0 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 4 7 = -1) (v16 : P.sgn 4 6 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause1876 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause1635 P h hp v8

private theorem clause1944 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1597 P h hp v0 v1 v2 v3 v4 v6 v7 v8 v9
  · exact clause1879 P h hp v5

private theorem clause1947 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = 1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1600 P h hp v0 v1 v2 v3 v4 v6 v7 v8 v9 v10 v11 v12
  · exact clause1879 P h hp v5

private theorem clause1952 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1617 P h hp v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11
  · exact clause1879 P h hp v4

private theorem clause1953 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1877 P h hp v0 v1 v2
  · exact clause1879 P h hp v1

private theorem clause1954 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1878 P h hp v2
  · exact clause1880 P h hp v0 v1 v2 v3

private theorem clause1955 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1878 P h hp v2
  · exact clause1881 P h hp v0 v1 v2 v3 v4

private theorem clause1956 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 6 0 4 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1878 P h hp v4
  · exact clause1882 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause1958 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1878 P h hp v1
  · exact clause1884 P h hp v0 v1 v2 v3

private theorem clause1960 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = false) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 3 7 = true) (v6 : P.lt 6 0 2 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1878 P h hp v7
  · exact clause1886 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause1962 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 3 7 = false) (v6 : P.lt 6 0 2 = true) (v7 : P.lt 7 3 4 = true) (v8 : P.lt 7 3 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 6 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1878 P h hp v9
  · exact clause1888 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause1994 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 5 7 = false) (v4 : P.lt 4 0 7 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1878 P h hp v5
  · exact clause1920 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause1996 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 5 0 7 = false) (v5 : P.lt 5 3 7 = false) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1878 P h hp v7
  · exact clause1922 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2000 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1926 P h hp v0 v1 v2
  · exact clause1879 P h hp v1

private theorem clause2001 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1927 P h hp v0 v1 v2 v3
  · exact clause1879 P h hp v1

private theorem clause2003 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1929 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause1879 P h hp v4

private theorem clause2010 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 3 2 6 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1936 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause1879 P h hp v5

private theorem clause2011 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1937 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause1879 P h hp v4

private theorem clause2012 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1938 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause1879 P h hp v7

private theorem clause2013 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1939 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause1879 P h hp v6

private theorem clause2014 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1940 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause1879 P h hp v7

private theorem clause2015 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1941 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause1879 P h hp v7

private theorem clause2016 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1942 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause1879 P h hp v7

private theorem clause2017 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 5 0 7 = true) (v5 : P.lt 6 0 2 = false) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 7 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause1943 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause1879 P h hp v7

private theorem clause2019 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause905 P h hp v0 v1 v2 v3 v5
  · exact clause1779 P h hp v1 v2 v4 v5

private theorem clause2026 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1719 P h hp v2 v5 v6
  · exact clause876 P h v0 hp v1 v3 v4 v6

private theorem clause2027 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1719 P h hp v2 v5 v6
  · exact clause1122 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause2042 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1724 P h hp v2 v3 v5 v6
  · exact clause1717 P h v0 hp v1 v4 v5

private theorem clause2043 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1724 P h hp v2 v4 v6 v7
  · exact clause2003 P h hp v0 v1 v2 v3 v5 v6 v8

private theorem clause2044 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1724 P h hp v3 v5 v7 v9
  · exact clause2010 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2045 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1724 P h hp v2 v4 v6 v8
  · exact clause2011 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause2046 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1724 P h hp v3 v7 v9 v11
  · exact clause2012 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2047 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1724 P h hp v3 v6 v8 v10
  · exact clause2013 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause2071 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1786 P h v0 hp v1 v2 v4 v5
  · exact clause1780 P h v0 hp v1 v2 v3 v4 v6

private theorem clause2072 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1797 P h v0 hp v1 v2 v4 v5 v6
  · exact clause1777 P h hp v2 v3 v5 v6

private theorem clause2073 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1952 P h v0 hp v4 v5 v6 v8 v9 v10 v12 v13 v14 v15
  · exact clause2016 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause2074 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1952 P h v0 hp v4 v5 v6 v8 v9 v10 v12 v13 v14 v15
  · exact clause2017 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause2076 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 0 7 = false) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 6 0 2 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1960 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v12
  · exact clause876 P h v0 hp v5 v8 v9 v11

private theorem clause2078 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 7 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 7 3 4 = true) (v7 : P.lt 7 3 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1962 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15
  · exact clause876 P h v0 hp v5 v10 v11 v14

private theorem clause2086 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1994 P h v0 v1 hp v2 v3 v5 v7 v8 v9 v10 v11
  · exact clause1121 P h v0 v1 hp v2 v4 v6 v7 v8

private theorem clause2088 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 5 0 7 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause1996 P h v0 hp v1 v2 v3 v4 v6 v7 v9 v10 v11 v12 v13 v14
  · exact clause1785 P h v0 hp v5 v8 v9 v10 v11

private theorem clause2092 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause2014 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause1717 P h v0 hp v4 v9 v10

private theorem clause2093 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause2015 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause1717 P h v0 hp v4 v9 v10

private theorem clause2096 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause70 P h v2 v3 hp v4 v5 v0 v6 v1
  · exact clause976 P h hp v5 v6

private theorem clause2099 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause71 P h v2 v3 hp v4 v5 v0 v6 v1
  · exact clause976 P h hp v5 v6

private theorem clause2100 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause72 P h v2 v3 hp v4 v5 v0 v6
  · exact clause958 P h v0 v1 hp v5 v6

private theorem clause2102 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause73 P h v2 v3 hp v4 v5 v0 v6 v1
  · exact clause974 P h hp v5 v6

private theorem clause2103 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause74 P h v2 v3 hp v4 v5 v0 v6 v1
  · exact clause974 P h hp v5 v6

private theorem clause2109 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause75 P h v2 v3 hp v4 v5 v6 v1
  · exact clause966 P h v0 v2 hp v4 v5 v6

private theorem clause2121 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause242 P h v1 hp v0 v5 v6 v2 v7
  · exact clause974 P h hp v3 v4

private theorem clause2138 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause243 P h v1 hp v0 v2 v7 v9 v4 v10 v5
  · exact clause1092 P h v0 hp v2 v3 v6 v7 v8 v10

private theorem clause2142 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause244 P h v1 hp v0 v2 v5 v7 v3 v8
  · exact clause794 P h v0 hp v2 v3 v4 v5 v6

private theorem clause2143 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause244 P h v1 hp v0 v2 v5 v7 v3 v8
  · exact clause795 P h hp v2 v3 v4 v5 v6

private theorem clause2149 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause244 P h v1 hp v0 v2 v6 v7 v3 v8
  · exact clause974 P h hp v4 v5

private theorem clause2156 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause245 P h v1 hp v0 v2 v5 v7 v3 v8 v4
  · exact clause794 P h v0 hp v2 v3 v4 v5 v6

private theorem clause2161 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause245 P h v1 hp v0 v2 v7 v8 v3 v9 v4
  · exact clause974 P h hp v5 v6

private theorem clause2166 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause810 P h hp v2 v4 v5
  · exact clause247 P h v1 hp v0 v2 v6 v7 v3 v8

private theorem clause2167 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause810 P h hp v2 v3 v4
  · exact clause961 P h v0 v1 hp v4 v5

private theorem clause2171 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause810 P h hp v2 v5 v6
  · exact clause2073 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause2172 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause810 P h hp v2 v5 v6
  · exact clause2092 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause2174 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause820 P h hp v3 v5 v6
  · exact clause968 P h v0 v1 v2 hp v4 v5 v6 v7

private theorem clause2175 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause820 P h hp v0 v1 v2
  · exact clause974 P h hp v2 v3

private theorem clause2183 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause832 P h v0 hp v2 v3 v4
  · exact clause966 P h v0 v1 hp v3 v4 v5

private theorem clause2184 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause832 P h v0 hp v1 v2 v3
  · exact clause976 P h hp v3 v4

private theorem clause2189 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause849 P h v0 hp v1 v2 v3 v6 v7
  · exact clause976 P h hp v4 v5

private theorem clause2192 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause856 P h v0 hp v2 v4 v6 v8
  · exact clause247 P h v1 hp v0 v2 v5 v7 v3 v8

private theorem clause2204 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause860 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause796 P h v0 hp v1 v2 v3 v5 v6

private theorem clause2217 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause962 P h v0 v1 hp v6 v9
  · exact clause796 P h v2 hp v3 v4 v5 v7 v8

private theorem clause2220 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause962 P h v0 v1 hp v2 v4
  · exact clause961 P h v0 v1 hp v2 v3

private theorem clause2221 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause962 P h v0 v1 hp v2 v4
  · exact clause976 P h hp v2 v3

private theorem clause2227 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause969 P h v0 v1 hp v2 v3 v4 v5
  · exact clause976 P h hp v3 v4

private theorem clause2240 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause971 P h v0 v2 hp v4 v5 v6
  · exact clause76 P h v2 v3 hp v4 v5 v6 v1

private theorem clause2253 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause972 P h hp v4 v5 v8
  · exact clause796 P h v0 hp v1 v2 v3 v6 v7

private theorem clause2256 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause972 P h hp v3 v4 v5
  · exact clause966 P h v0 v1 hp v2 v3 v4

private theorem clause2260 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause972 P h hp v6 v7 v14
  · exact clause2074 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause2261 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause972 P h hp v6 v7 v14
  · exact clause2093 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause2305 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause1090 P h v2 hp v3 v4 v6 v7 v8 v9
  · exact clause961 P h v0 v1 hp v5 v6

private theorem clause2306 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause1090 P h v1 hp v3 v4 v7 v8 v9 v10
  · exact clause966 P h v0 v2 hp v5 v6 v7

private theorem clause2309 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = 1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause1091 P h v0 hp v2 v3 v5 v6 v7 v8 v10
  · exact clause246 P h v1 hp v0 v2 v7 v9 v4 v10

private theorem clause2311 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause1091 P h v0 hp v1 v2 v4 v5 v6 v8 v9
  · exact clause796 P h v0 hp v1 v3 v4 v6 v7

private theorem clause2315 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause1091 P h v1 hp v3 v4 v5 v8 v9 v10 v11
  · exact clause966 P h v0 v2 hp v6 v7 v8

private theorem clause2336 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause2076 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause976 P h hp v6 v7

private theorem clause2339 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause2078 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause796 P h v2 hp v3 v5 v6 v11 v12

private theorem clause2342 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause2088 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9 v10 v12 v13 v14 v15
  · exact clause796 P h v1 hp v3 v5 v6 v10 v11

private theorem clause2345 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause154 P h v1 v3 v5 v6 hp v4 v0
  · exact clause1163 P h hp v1 v2 v4 v5 v6

private theorem clause2348 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause619 P h hp v0 v1 v3 v5 v7 v8 v9
  · exact clause1163 P h hp v1 v2 v4 v5 v6

private theorem clause2350 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1048 P h hp v0 v1 v2 v3 v4 v5
  · exact clause1047 P h hp v0 v2 v3 v5

private theorem clause2351 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1049 P h hp v1 v2 v5 v6 v7
  · exact clause637 P h hp v0 v1 v3 v4 v6 v8

private theorem clause2353 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1049 P h hp v1 v2 v3 v4 v5
  · exact clause1047 P h hp v0 v2 v3 v5

private theorem clause2354 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1049 P h hp v1 v2 v5 v6 v7
  · exact clause1209 P h hp v0 v1 v3 v4 v5 v6 v7

private theorem clause2355 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1049 P h hp v1 v2 v5 v6 v7
  · exact clause1236 P h hp v0 v1 v3 v4 v5 v6 v7

private theorem clause2359 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1049 P h hp v2 v3 v5 v6 v7
  · exact clause1270 P h v0 v1 hp v4 v6 v7 v8

private theorem clause2362 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1051 P h hp v1 v2 v3 v4 v5 v6
  · exact clause1047 P h hp v0 v2 v4 v6

private theorem clause2366 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1051 P h hp v2 v3 v4 v6 v7 v8
  · exact clause1270 P h v0 v1 hp v5 v7 v8 v9

private theorem clause2368 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1139 P h hp v2 v3 v5 v6
  · exact clause150 P h v1 v5 v6 hp v4 v0

private theorem clause2369 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 6 0 4 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1139 P h hp v1 v2 v4 v5
  · exact clause1065 P h hp v0 v1 v3 v5

private theorem clause2376 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1141 P h v0 v1 hp v3 v5 v7 v8 v9
  · exact clause150 P h v4 v7 v8 hp v6 v2

private theorem clause2387 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1165 P h hp v0 v1 v3 v4 v6 v7 v8
  · exact clause1088 P h hp v0 v2 v5 v8

private theorem clause2389 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1173 P h hp v3 v4 v5
  · exact clause1047 P h hp v0 v1 v2 v4

private theorem clause2390 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1173 P h hp v3 v4 v5
  · exact clause1088 P h hp v0 v1 v2 v4

private theorem clause2391 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1173 P h hp v4 v5 v6
  · exact clause1162 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2392 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1173 P h hp v3 v4 v5
  · exact clause1163 P h hp v0 v1 v2 v3 v4

private theorem clause2393 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1173 P h hp v4 v5 v6
  · exact clause1164 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2394 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1173 P h hp v4 v5 v6
  · exact clause1166 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2400 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1197 P h hp v2 v3 v5 v6
  · exact clause153 P h v1 v5 v6 hp v4 v0

private theorem clause2401 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 0 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1197 P h hp v2 v3 v6 v7
  · exact clause155 P h v1 v4 v6 v7 hp v5 v0

private theorem clause2404 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 6 0 4 = false) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1197 P h hp v1 v2 v4 v5
  · exact clause1088 P h hp v0 v1 v3 v5

private theorem clause2411 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1198 P h hp v0 v1 v3 v5 v6 v7
  · exact clause1050 P h hp v1 v2 v4 v5 v6 v7

private theorem clause2415 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1199 P h hp v1 v2 v3 v4 v5 v6
  · exact clause153 P h v1 v5 v6 hp v4 v0

private theorem clause2417 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1199 P h hp v2 v4 v5 v10 v11 v12
  · exact clause2339 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2433 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1201 P h v0 v1 hp v3 v6 v8 v9 v10
  · exact clause155 P h v4 v5 v8 v9 hp v7 v2

private theorem clause2437 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1201 P h v0 v1 hp v3 v5 v7 v8 v9
  · exact clause1088 P h hp v2 v4 v6 v8

private theorem clause2445 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 6 0 4 = true) (v6 : P.lt 7 3 4 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1203 P h v0 hp v2 v3 v5 v6 v7 v9 v10 v11 v12
  · exact clause1088 P h hp v1 v4 v8 v10

private theorem clause2449 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1205 P h v0 hp v2 v3 v5 v6 v8 v9 v10 v11
  · exact clause1088 P h hp v1 v4 v7 v9

private theorem clause2452 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v3 v4 v5
  · exact clause153 P h v1 v3 v4 hp v2 v0

private theorem clause2453 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v4 v5 v6
  · exact clause155 P h v1 v2 v4 v5 hp v3 v0

private theorem clause2456 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v3 v4 v5
  · exact clause1047 P h hp v0 v1 v2 v4

private theorem clause2458 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v3 v4 v5
  · exact clause1088 P h hp v0 v1 v2 v4

private theorem clause2459 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v5 v6 v7
  · exact clause1209 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause2460 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v4 v5 v6
  · exact clause1230 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2461 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v5 v6 v7
  · exact clause1236 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause2463 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v4 v5 v6
  · exact clause1264 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause2472 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v7 v8 v10
  · exact clause2086 P h v0 hp v1 v2 v3 v4 v5 v6 v8 v9 v10 v11

private theorem clause2474 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause1206 P h hp v8 v9 v10
  · exact clause2336 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v11

private theorem clause2536 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause2044 P h v0 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause150 P h v2 v9 v10 hp v8 v1

private theorem clause2537 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause51 P h v4 v2 hp v3 v5 v7
  · exact clause802 P h v0 v1 v2 v4 hp v5 v6 v7

private theorem clause2538 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause51 P h v4 v2 hp v3 v5 v7
  · exact clause811 P h v0 v1 v2 v4 hp v5 v6 v7

private theorem clause2539 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause51 P h v4 v2 hp v3 v5 v7
  · exact clause812 P h v0 v1 v2 v4 hp v5 v6 v7

private theorem clause2540 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause51 P h v4 v2 hp v3 v5 v7
  · exact clause843 P h v0 v1 v2 v4 hp v5 v6 v7

private theorem clause2555 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause52 P h v4 v2 hp v3 v5 v7 v1
  · exact clause822 P h v0 v2 v4 hp v5 v6 v7

private theorem clause2556 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause52 P h v4 v2 hp v3 v5 v7 v1
  · exact clause834 P h v0 v2 v4 hp v5 v6 v7

private theorem clause2558 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause53 P h v4 v2 hp v3 v5 v7
  · exact clause821 P h v0 v1 v2 v4 hp v5 v6 v7

private theorem clause2559 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause53 P h v4 v2 hp v3 v5 v7
  · exact clause823 P h v0 v1 v2 v4 hp v5 v6 v7

private theorem clause2564 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause68 P h v2 hp v5 v6 v0 v7 v1
  · exact clause1588 P h v1 v2 v3 v4 hp v7 v8 v9

private theorem clause2576 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause189 P h v1 hp v5 v8 v3 v9 v2
  · exact clause822 P h v0 v2 v4 hp v5 v6 v7

private theorem clause2580 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause190 P h v1 hp v4 v7 v3 v8
  · exact clause69 P h v2 hp v4 v5 v0 v6 v1

private theorem clause2584 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1161 P h v3 hp v6 v7
  · exact clause54 P h v3 v1 hp v2 v4 v5 v0

private theorem clause2589 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1161 P h v3 hp v7 v8
  · exact clause821 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause2590 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1161 P h v2 hp v6 v7
  · exact clause834 P h v0 v1 v2 hp v3 v4 v5

private theorem clause2594 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1161 P h v2 hp v5 v6
  · exact clause1169 P h v0 v1 hp v3 v4 v5 v6 v7 v8

private theorem clause2595 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1161 P h v3 hp v6 v7
  · exact clause1170 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9

private theorem clause2604 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1175 P h v3 hp v6 v7
  · exact clause54 P h v3 v1 hp v2 v4 v5 v0

private theorem clause2610 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1175 P h v2 hp v6 v7
  · exact clause822 P h v0 v1 v2 hp v3 v4 v5

private theorem clause2619 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1175 P h v2 hp v4 v5
  · exact clause1531 P h v0 v1 hp v3 v6 v7 v8

private theorem clause2620 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1175 P h v4 hp v6 v7
  · exact clause1537 P h v0 v1 v2 v3 hp v5 v8

private theorem clause2654 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1213 P h v3 v4 hp v5 v6 v9 v10 v11
  · exact clause54 P h v4 v1 hp v2 v7 v8 v0

private theorem clause2662 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1213 P h v2 v3 hp v4 v5 v7 v8 v9
  · exact clause1531 P h v0 v1 hp v6 v10 v11 v12

private theorem clause2669 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1221 P h v3 v4 hp v5 v8 v9 v10
  · exact clause54 P h v4 v1 hp v2 v6 v7 v0

private theorem clause2681 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.lt 7 3 5 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1229 P h v3 v4 hp v5 v6 v9 v10 v11
  · exact clause54 P h v4 v1 hp v2 v7 v8 v0

private theorem clause2688 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.lt 7 3 5 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1229 P h v3 v4 hp v5 v6 v10 v11 v12
  · exact clause823 P h v0 v1 v2 v4 hp v7 v8 v9

private theorem clause2689 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1229 P h v2 v3 hp v4 v5 v9 v10 v11
  · exact clause834 P h v0 v1 v3 hp v6 v7 v8

private theorem clause2702 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1240 P h v0 v1 v2 v4 hp v5 v7
  · exact clause55 P h v4 v2 hp v3 v5 v6 v1

private theorem clause2707 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1259 P h v0 v1 v3 hp v4 v7
  · exact clause822 P h v0 v2 v3 hp v4 v5 v6

private theorem clause2708 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1259 P h v0 v1 v4 hp v5 v8
  · exact clause1588 P h v1 v2 v3 v4 hp v6 v7 v8

private theorem clause2713 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1269 P h v0 v1 v3 hp v4 v7
  · exact clause822 P h v0 v2 v3 hp v4 v5 v6

private theorem clause2716 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1274 P h v1 v3 v4 hp v5 v6 v9 v10
  · exact clause822 P h v0 v2 v4 hp v6 v7 v8

private theorem clause2719 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1282 P h v0 v1 v2 v3 hp v4 v5 v7 v8
  · exact clause55 P h v3 v1 hp v2 v5 v6 v0

private theorem clause2720 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1956 P h v2 v3 hp v5 v6 v7 v8 v9 v10
  · exact clause55 P h v4 v1 hp v2 v6 v7 v0

private theorem clause2723 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause1956 P h v2 v3 hp v5 v6 v8 v9 v10 v11
  · exact clause834 P h v0 v1 v4 hp v6 v7 v8

private theorem clause2730 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 6 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2174 P h v0 v1 v2 v4 hp v6 v7 v8
  · exact clause1588 P h v1 v2 v3 v5 hp v8 v9 v10

private theorem clause2746 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2368 P h v1 v4 v5 hp v8 v9 v10
  · exact clause54 P h v5 v2 hp v3 v6 v7 v0

private theorem clause2754 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2368 P h v2 v3 v4 hp v6 v7 v8
  · exact clause1531 P h v0 v1 hp v5 v9 v10 v11

private theorem clause2767 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = true) (v4 : P.lt 4 0 7 = false) (v5 : P.lt 6 0 3 = true) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2369 P h v2 v5 hp v6 v7 v8
  · exact clause1537 P h v0 v1 v3 v4 hp v6 v9

private theorem clause2768 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2369 P h v1 v4 hp v5 v6 v7
  · exact clause1588 P h v0 v2 v3 v4 hp v5 v7 v8

private theorem clause2785 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2400 P h v1 v3 v4 hp v8 v9 v10
  · exact clause834 P h v0 v2 v4 hp v5 v6 v7

private theorem clause2790 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 6 0 3 = true) (v6 : P.lt 7 3 5 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2401 P h v1 v4 v5 hp v6 v9 v10 v11
  · exact clause54 P h v5 v2 hp v3 v7 v8 v0

private theorem clause2807 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2404 P h v1 v4 hp v6 v7 v8
  · exact clause54 P h v4 v2 hp v3 v5 v6 v0

private theorem clause2808 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2404 P h v2 v4 hp v7 v8 v9
  · exact clause823 P h v0 v1 v3 v4 hp v5 v6 v7

private theorem clause2811 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause2404 P h v1 v4 hp v7 v8 v9
  · exact clause2445 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11

private theorem clause2819 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause1776 P h hp v1 v2 v3
  · exact clause1796 P h hp v0 v1 v2 v3

private theorem clause2820 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause1776 P h hp v1 v4 v5
  · exact clause2072 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2826 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2027 P h hp v0 v1 v2 v3 v4 v5
  · exact clause2026 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2827 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2042 P h hp v0 v1 v3 v4 v5 v7
  · exact clause2045 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause2828 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2042 P h hp v1 v2 v6 v7 v8 v10
  · exact clause2046 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause2829 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2042 P h hp v1 v2 v5 v6 v7 v9
  · exact clause2047 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2830 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2042 P h hp v2 v3 v5 v6 v7 v9
  · exact clause2536 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2835 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2071 P h hp v2 v3 v5 v6 v7 v8
  · exact clause1944 P h hp v0 v1 v2 v3 v4 v5 v6 v8 v9

private theorem clause2837 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = 1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2071 P h hp v1 v2 v5 v6 v7 v8
  · exact clause1947 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2842 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2172 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause2171 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2843 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2261 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause2260 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2845 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 7 = -1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2342 P h hp v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause2417 P h hp v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v15

private theorem clause2858 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause2472 P h hp v0 v1 v3 v4 v6 v7 v8 v9 v10 v11 v12
  · exact clause2474 P h hp v0 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12

private theorem clause2871 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v1 hp
  · exact clause211 P h v1 hp v0

private theorem clause2872 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2019 P h v0 v1 v2 hp v3 v4
  · exact clause871 P h v0 v2 hp

private theorem clause2873 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2043 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause871 P h v1 v4 hp

private theorem clause2877 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 7 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2827 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8
  · exact clause871 P h v0 v3 hp

private theorem clause2878 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2828 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause871 P h v1 v6 hp

private theorem clause2879 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2829 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause871 P h v1 v5 hp

private theorem clause2880 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2830 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause871 P h v2 v5 hp

private theorem clause2881 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2835 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8
  · exact clause871 P h v2 v5 hp

private theorem clause2883 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = 1) (v9 : P.sgn 4 6 = 1) (v10 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2837 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause871 P h v1 v5 hp

private theorem clause2887 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2842 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12
  · exact clause871 P h v2 v6 hp

private theorem clause2888 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 7 = -1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2843 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12
  · exact clause871 P h v2 v6 hp

private theorem clause2889 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause213 P h v1 hp v0
  · exact clause874 P h v0 v1 hp

private theorem clause2890 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v2 hp
  · exact clause875 P h v0 v1 v2 hp v3

private theorem clause2891 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v2 hp
  · exact clause877 P h v0 v1 v2 hp v3

private theorem clause2892 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v7 hp
  · exact clause2720 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9

private theorem clause2895 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v8 hp
  · exact clause2723 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause2899 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v2 hp
  · exact clause2820 P h v0 v1 v2 hp v3 v4

private theorem clause2901 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v2 hp
  · exact clause2826 P h v0 v1 v2 hp v3 v4

private theorem clause2906 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 7 = -1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v8 hp
  · exact clause2845 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14

private theorem clause2917 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause212 P h v6 hp
  · exact clause2858 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11

private theorem clause2930 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2819 P h hp v0 v2 v3
  · exact clause2889 P h hp v1

private theorem clause2931 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2819 P h hp v0 v2 v3
  · exact clause2899 P h hp v0 v1 v2 v3

private theorem clause2932 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2871 P h hp v1
  · exact clause2890 P h hp v0 v1 v2

private theorem clause2933 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2871 P h hp v1
  · exact clause2891 P h hp v0 v1 v2

private theorem clause2934 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2871 P h hp v6
  · exact clause2892 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause2937 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2871 P h hp v7
  · exact clause2895 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause2942 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2871 P h hp v1
  · exact clause2901 P h hp v0 v1 v2 v3

private theorem clause2947 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 7 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2871 P h hp v7
  · exact clause2906 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2958 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2871 P h hp v5
  · exact clause2917 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause2971 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2872 P h hp v0 v1 v2 v3
  · exact clause2889 P h hp v1

private theorem clause2972 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2873 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause2889 P h hp v3

private theorem clause2976 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2877 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause2889 P h hp v2

private theorem clause2977 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2878 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause2889 P h hp v5

private theorem clause2978 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2879 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2889 P h hp v4

private theorem clause2979 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 7 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2880 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2889 P h hp v4

private theorem clause2980 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2881 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause2889 P h hp v4

private theorem clause2982 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = 1) (v8 : P.sgn 4 6 = 1) (v9 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2883 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2889 P h hp v4

private theorem clause2986 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2887 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2889 P h hp v5

private theorem clause2987 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2888 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2889 P h hp v5

private theorem clause2988 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause187 P h v0 v4 hp v5 v1 v2
  · exact clause165 P h v3 v4 hp

private theorem clause2989 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v0 v3 hp
  · exact clause165 P h v1 v2 hp

private theorem clause2990 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1479 P h v0 v1 v2 v4 hp v5
  · exact clause165 P h v3 v4 hp

private theorem clause2991 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1955 P h v0 v1 v2 v3 hp
  · exact clause165 P h v1 v2 hp

private theorem clause2993 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause239 P h v0 v3 hp v1
  · exact clause166 P h v1 v2 hp v0

private theorem clause2994 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause603 P h v1 v2 hp v4
  · exact clause166 P h v1 v3 hp v0

private theorem clause3004 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) (v9 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause2982 P h v0 v2 v3 v4 v5 v6 v7 hp v8 v9
  · exact clause166 P h v3 v4 hp v1

private theorem clause3008 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1954 P h v0 v1 v2 hp
  · exact clause238 P h v0 v3 hp v1

private theorem clause3014 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause2138 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9
  · exact clause238 P h v1 v7 hp v4

private theorem clause3016 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause2309 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9
  · exact clause238 P h v1 v7 hp v4

private theorem clause3019 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause603 P h v1 v2 hp v4
  · exact clause241 P h v0 v3 hp

private theorem clause3021 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1958 P h v0 v1 v2 hp
  · exact clause241 P h v0 v2 hp

private theorem clause3022 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v2 v3 hp
  · exact clause255 P h v0 v1 v4 hp v2 v5

private theorem clause3023 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause239 P h v0 v3 hp v1
  · exact clause616 P h v1 v2 hp v4

private theorem clause3024 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v0 v3 hp
  · exact clause616 P h v1 v2 hp v4

private theorem clause3029 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v3 v5 hp
  · exact clause617 P h v0 v1 v2 v3 v4 hp v6

private theorem clause3030 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v1 v4 hp
  · exact clause1171 P h v0 v1 v2 v3 v5 v6 hp v7

private theorem clause3032 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v2 v5 hp
  · exact clause1172 P h v0 v1 v2 v3 v4 v6 v7 hp v8

private theorem clause3036 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v3 v6 hp
  · exact clause1267 P h v0 v1 v2 v3 v4 v5 hp v7

private theorem clause3038 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v3 v6 hp
  · exact clause1273 P h v0 v1 v2 v3 v4 v5 hp v7

private theorem clause3041 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause603 P h v2 v3 hp v4
  · exact clause1484 P h v0 v1 v2 v3 hp v4

private theorem clause3043 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause603 P h v2 v3 hp v6
  · exact clause1487 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause3046 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause187 P h v1 v4 hp v5 v2 v3
  · exact clause1496 P h v0 v1 v2 v3 v4 hp v5

private theorem clause3051 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause239 P h v1 v3 hp v2
  · exact clause1512 P h v0 v1 hp v4 v5

private theorem clause3053 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v2 v4 hp
  · exact clause1515 P h v0 v1 v2 v3 v5 v6 hp v7 v8

private theorem clause3056 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 6 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause239 P h v1 v3 hp v2
  · exact clause1530 P h v0 v1 hp v4 v5

private theorem clause3059 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v2 v4 hp
  · exact clause1533 P h v0 v1 v2 v3 v5 v6 hp v7 v8

private theorem clause3065 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = true) (v1 : P.sgn 0 4 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1953 P h v0 v1 hp
  · exact clause2000 P h v0 v1 hp

private theorem clause3066 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v0 v1 hp
  · exact clause2001 P h v0 v1 v2 hp

private theorem clause3071 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v2 v3 hp
  · exact clause2121 P h v0 v1 v2 v4 v5 v6 hp v7

private theorem clause3074 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v5 hp
  · exact clause2142 P h v0 v1 v2 v3 v4 v6 v7 hp v8

private theorem clause3075 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v5 hp
  · exact clause2143 P h v0 v1 v2 v3 v4 v6 v7 hp v8

private theorem clause3077 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v4 hp
  · exact clause2149 P h v0 v1 v2 v3 v5 v6 v7 hp v8

private theorem clause3080 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v5 hp
  · exact clause2156 P h v0 v1 v2 v3 v4 v6 v7 hp v8

private theorem clause3083 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v5 hp
  · exact clause2161 P h v0 v1 v2 v3 v4 v6 v7 v8 hp v9

private theorem clause3086 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v4 hp
  · exact clause2166 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause3087 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v4 hp
  · exact clause2192 P h v0 v1 v2 v3 v5 v6 v7 hp v8

private theorem clause3088 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v2 v4 hp
  · exact clause2348 P h v0 v1 v2 v3 v5 v6 v7 hp v8 v9

private theorem clause3093 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v3 v8 hp
  · exact clause2449 P h v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 hp v11

private theorem clause3106 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v3 v8 hp
  · exact clause2576 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v9

private theorem clause3112 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v3 v7 hp
  · exact clause2580 P h v0 v1 v2 v3 v4 v5 v6 hp v8

private theorem clause3113 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v1 v5 hp
  · exact clause2594 P h v0 v1 v2 v3 v4 v6 v7 hp v8

private theorem clause3115 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v2 v6 hp
  · exact clause2595 P h v0 v1 v2 v3 v4 v5 v7 v8 hp v9

private theorem clause3121 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v4 hp
  · exact clause2619 P h v0 v1 v2 v4 v5 v6 hp v7 v8

private theorem clause3124 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v4 v6 hp
  · exact clause2662 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11

private theorem clause3128 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v3 v9 hp
  · exact clause2716 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v10

private theorem clause3132 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1954 P h v2 v4 v5 hp
  · exact clause2719 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause3136 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v5 v6 hp
  · exact clause2754 P h v0 v1 v2 v3 v4 v6 v7 v8 v9 hp v10 v11

private theorem clause3141 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v3 v8 hp
  · exact clause2811 P h v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 hp v11

private theorem clause3148 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v1 v8 hp
  · exact clause2947 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12

private theorem clause3151 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause240 P h v1 v6 hp
  · exact clause2958 P h v0 v1 v2 v3 v4 v5 v7 v8 hp v9 v10

private theorem clause3153 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v2 v3 hp
  · exact clause2972 P h v0 v1 v3 v4 v5 v6 hp

private theorem clause3158 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v1 v2 hp
  · exact clause2976 P h v0 v2 v3 v4 v5 v6 hp v7

private theorem clause3160 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v2 v4 hp
  · exact clause2977 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9

private theorem clause3161 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v2 v3 hp
  · exact clause2978 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8

private theorem clause3162 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v4 hp
  · exact clause2979 P h v0 v1 v2 v4 v5 v6 v7 v8 hp v9

private theorem clause3164 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v4 hp
  · exact clause2986 P h v0 v1 v2 v4 v5 v6 v7 v8 v9 hp v10 v11

private theorem clause3165 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause164 P h v3 v4 hp
  · exact clause2987 P h v0 v1 v2 v4 v5 v6 v7 v8 v9 hp v10 v11

private theorem clause3167 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3022 P h v0 v1 v2 v4 v6 hp
  · exact clause819 P h v0 v3 v4 v5 v7 hp

private theorem clause3197 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause2311 P h v0 v1 v2 v3 v4 v6 v7 v8 v9 hp
  · exact clause2204 P h v0 v1 v3 v4 v5 v7 v8 hp

private theorem clause3234 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 7 3 4 = true) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3148 P h v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause2217 P h v0 v1 v2 v4 v5 v6 v8 v10 v11 hp

private theorem clause3238 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause2305 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause2220 P h v0 v1 v5 v6 hp

private theorem clause3243 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3004 P h v2 v3 v4 v5 v6 v8 v9 v10 v11 hp
  · exact clause2220 P h v0 v1 v7 v8 hp

private theorem clause3246 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3051 P h v2 v3 v4 v7 v8 hp
  · exact clause2220 P h v0 v1 v5 v6 hp

private theorem clause3250 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 4 0 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3056 P h v2 v3 v4 v7 v8 hp
  · exact clause2220 P h v0 v1 v5 v6 hp

private theorem clause3256 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3121 P h v0 v1 v2 v3 v4 v7 v8 v9 hp
  · exact clause2220 P h v0 v1 v5 v6 hp

private theorem clause3257 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3124 P h v0 v1 v2 v3 v4 v5 v6 v9 v10 v11 v12 hp
  · exact clause2220 P h v0 v1 v7 v8 hp

private theorem clause3258 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3136 P h v0 v1 v2 v3 v4 v5 v6 v9 v10 v11 v12 hp
  · exact clause2220 P h v0 v1 v7 v8 hp

private theorem clause3283 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 7 = true) (v4 : P.lt 5 3 7 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3151 P h v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2221 P h v0 v1 v6 v7 hp

private theorem clause3287 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3148 P h v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause2227 P h v1 v2 v6 v7 v8 hp

private theorem clause3290 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 4 0 7 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3151 P h v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause2227 P h v1 v2 v4 v5 v6 hp

private theorem clause3301 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause2311 P h v0 v1 v2 v3 v4 v6 v7 v8 v9 hp
  · exact clause2253 P h v0 v1 v3 v4 v5 v6 v7 v8 hp

private theorem clause3307 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause2306 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause2256 P h v0 v2 v5 v6 v7 hp

private theorem clause3308 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause2315 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause2256 P h v0 v2 v6 v7 v8 hp

private theorem clause3328 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3016 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause3014 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp

private theorem clause3329 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause2351 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause3043 P h v0 v2 v3 v4 v5 v7 v8 hp

private theorem clause3347 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3022 P h v0 v2 v3 v4 v7 hp
  · exact clause3071 P h v0 v1 v3 v4 v5 v6 v7 hp

private theorem clause3366 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3080 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause3074 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause3368 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3053 P h v0 v3 v4 v5 v6 v7 v9 v10 hp
  · exact clause3075 P h v0 v1 v2 v4 v5 v6 v7 v8 hp

private theorem clause3385 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3059 P h v0 v3 v4 v5 v6 v9 v10 v11 hp
  · exact clause3077 P h v0 v1 v2 v4 v6 v7 v8 v9 hp

private theorem clause3386 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3083 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause3077 P h v0 v1 v2 v3 v5 v6 v7 v8 hp

private theorem clause3403 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3053 P h v0 v3 v4 v5 v6 v8 v9 v10 hp
  · exact clause3086 P h v0 v1 v2 v4 v6 v7 v8 hp

private theorem clause3405 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3059 P h v0 v3 v4 v5 v6 v8 v9 v10 hp
  · exact clause3086 P h v0 v1 v2 v4 v6 v7 v8 hp

private theorem clause3410 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3053 P h v0 v3 v4 v5 v6 v8 v10 v11 hp
  · exact clause3087 P h v0 v1 v2 v4 v6 v7 v8 v9 hp

private theorem clause3413 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3059 P h v0 v3 v4 v5 v6 v8 v10 v11 hp
  · exact clause3087 P h v0 v1 v2 v4 v6 v7 v8 v9 hp

private theorem clause3419 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3059 P h v0 v2 v3 v4 v5 v6 v8 v9 hp
  · exact clause3088 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause3433 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3022 P h v0 v2 v4 v5 v8 hp
  · exact clause3164 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp

private theorem clause3436 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause3059 P h v0 v2 v3 v4 v5 v8 v10 v11 hp
  · exact clause3165 P h v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 hp

private theorem clause3439 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause56 P h v1 v0 hp v2 v3
  · exact clause3065 P h hp v2

private theorem clause3440 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause57 P h v2 v1 hp v4 v5 v0
  · exact clause2989 P h hp v3 v4 v6

private theorem clause3442 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause57 P h v2 v1 hp v3 v4 v0
  · exact clause3021 P h hp v3 v5

private theorem clause3453 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause57 P h v3 v2 hp v4 v6 v1
  · exact clause3112 P h v0 v1 v2 hp v4 v5 v6 v7 v8

private theorem clause3457 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause58 P h v1 v0 hp v3 v4
  · exact clause2989 P h hp v2 v3 v5

private theorem clause3459 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause58 P h v1 v0 hp v2 v3
  · exact clause3021 P h hp v2 v4

private theorem clause3469 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause58 P h v3 v2 hp v5 v6
  · exact clause3093 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause3475 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause58 P h v3 v2 hp v5 v6
  · exact clause3141 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause3476 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause1586 P h v0 v1 hp v2 v4 v5 v6 v7
  · exact clause3021 P h hp v3 v5

private theorem clause3480 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2096 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3065 P h hp v3

private theorem clause3483 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2099 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3065 P h hp v3

private theorem clause3484 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2100 P h v0 v1 v2 hp v4 v5 v6
  · exact clause2989 P h hp v3 v4 v7

private theorem clause3486 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2100 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3021 P h hp v3 v6

private theorem clause3491 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2102 P h v0 v1 v2 hp v4 v5 v6
  · exact clause2989 P h hp v3 v4 v7

private theorem clause3493 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2102 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3021 P h hp v3 v6

private theorem clause3498 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2103 P h v0 v1 v2 hp v4 v5 v6
  · exact clause2989 P h hp v3 v4 v7

private theorem clause3500 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2103 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3021 P h hp v3 v6

private theorem clause3504 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2109 P h v0 v1 v2 hp v4 v5 v6
  · exact clause2989 P h hp v3 v4 v7

private theorem clause3506 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2109 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3021 P h hp v3 v6

private theorem clause3513 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2240 P h v0 v1 v2 hp v4 v5 v6
  · exact clause2989 P h hp v3 v4 v7

private theorem clause3515 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2240 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3021 P h hp v3 v6

private theorem clause3517 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2240 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3029 P h v0 v1 v2 hp v3 v6 v7

private theorem clause3523 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2537 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3065 P h hp v4

private theorem clause3526 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2538 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3065 P h hp v4

private theorem clause3529 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2539 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3065 P h hp v4

private theorem clause3532 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2540 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3065 P h hp v4

private theorem clause3540 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2555 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3106 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause3544 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2556 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3021 P h hp v4 v7

private theorem clause3549 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2558 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3021 P h hp v4 v7

private theorem clause3552 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2559 P h v0 v1 v2 hp v3 v5 v6 v7
  · exact clause2989 P h hp v4 v5 v8

private theorem clause3554 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2559 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3021 P h hp v4 v7

private theorem clause3557 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2564 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause59 P h v3 v2 hp v4 v6 v1

private theorem clause3559 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2584 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause3065 P h hp v3

private theorem clause3567 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2604 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause3065 P h hp v3

private theorem clause3571 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2620 P h v0 v1 v2 hp v3 v5 v6 v7 v8
  · exact clause59 P h v3 v2 hp v4 v5 v1

private theorem clause3575 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2654 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v6

private theorem clause3578 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2669 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause3065 P h hp v5

private theorem clause3582 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2681 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v6

private theorem clause3585 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2702 P h v0 v1 v2 hp v3 v4 v5 v7
  · exact clause3021 P h hp v4 v6

private theorem clause3595 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2708 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause59 P h v3 v2 hp v4 v5 v1

private theorem clause3596 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2730 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause59 P h v4 v2 hp v5 v7 v1

private theorem clause3597 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2746 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause3065 P h hp v5

private theorem clause3601 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2767 P h v0 v1 v2 v3 hp v4 v6 v7 v8 v9
  · exact clause59 P h v4 v3 hp v5 v6 v1

private theorem clause3603 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2768 P h v0 v1 v2 hp v3 v5 v6 v7 v8
  · exact clause59 P h v3 v2 hp v4 v5 v0

private theorem clause3609 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2790 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v6

private theorem clause3614 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2807 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause3065 P h hp v4

private theorem clause3615 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2934 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause2989 P h hp v3 v4 v6

private theorem clause3618 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2937 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause2989 P h hp v3 v4 v7

private theorem clause3620 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2980 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause3065 P h hp v2

private theorem clause3622 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2988 P h v0 v1 hp v2 v3 v5
  · exact clause2989 P h hp v2 v3 v4

private theorem clause3625 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2990 P h v0 v1 hp v2 v3 v5
  · exact clause2989 P h hp v2 v3 v4

private theorem clause3628 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2991 P h hp v0 v1 v2
  · exact clause3021 P h hp v1 v2

private theorem clause3630 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2993 P h hp v0 v1 v2
  · exact clause3065 P h hp v1

private theorem clause3631 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause2994 P h hp v0 v1 v2 v3
  · exact clause3065 P h hp v2

private theorem clause3645 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v3 v4 v6
  · exact clause59 P h v2 v1 hp v4 v5 v0

private theorem clause3646 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v0 v2 v3
  · exact clause3024 P h hp v0 v1 v3 v4

private theorem clause3647 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v3 v4 v5
  · exact clause3029 P h v0 v1 v2 hp v4 v5 v6

private theorem clause3648 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v1 v2 v3
  · exact clause3030 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause3649 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v2 v3 v4
  · exact clause3032 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause3652 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v3 v4 v5
  · exact clause3036 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause3653 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v3 v4 v5
  · exact clause3038 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause3661 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v2 v3 v4
  · exact clause3113 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause3662 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v3 v4 v5
  · exact clause3115 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause3665 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v4 v5 v8
  · exact clause3128 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause3669 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v4 v6 v9
  · exact clause3234 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause3671 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v4 v5 v8
  · exact clause3283 P h v0 v1 v2 hp v3 v5 v6 v7 v8 v9 v10 v11

private theorem clause3672 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v3 v5 v8
  · exact clause3287 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause3673 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3008 P h hp v3 v4 v7
  · exact clause3290 P h v0 v1 hp v2 v4 v5 v6 v7 v8 v9 v10

private theorem clause3675 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3023 P h hp v0 v1 v3 v4
  · exact clause3021 P h hp v2 v3

private theorem clause3679 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3041 P h v0 hp v1 v2 v4
  · exact clause3019 P h hp v1 v2 v3 v4

private theorem clause3690 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3046 P h v0 v1 v2 hp v4 v6
  · exact clause59 P h v3 v2 hp v4 v5 v1

private theorem clause3691 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3046 P h v0 v1 v2 hp v3 v5
  · exact clause3021 P h hp v3 v4

private theorem clause3692 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3132 P h v0 v1 hp v2 v3 v4 v5 v7
  · exact clause3021 P h hp v4 v6

private theorem clause3712 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3243 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v5

private theorem clause3714 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3246 P h v0 v1 v2 hp v3 v5 v6 v7 v8
  · exact clause3021 P h hp v4 v7

private theorem clause3716 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3250 P h v0 v1 v2 hp v3 v5 v6 v7 v8
  · exact clause3021 P h hp v4 v7

private theorem clause3738 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3328 P h v0 hp v1 v2 v3 v4 v6 v7 v8
  · exact clause3065 P h hp v5

private theorem clause3753 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3347 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause3065 P h hp v3

private theorem clause3770 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3366 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause3065 P h hp v4

private theorem clause3772 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3368 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause3065 P h hp v5

private theorem clause3789 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3385 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v5

private theorem clause3790 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3386 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause3065 P h hp v4

private theorem clause3807 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3403 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause3065 P h hp v5

private theorem clause3809 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3405 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause3065 P h hp v5

private theorem clause3814 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3410 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v5

private theorem clause3817 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3413 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v5

private theorem clause3828 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3433 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v4

private theorem clause3831 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 7
  · exact clause3436 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause3065 P h hp v4

private theorem clause3833 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v8
  · exact clause1100 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause3834 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v5 v7
  · exact clause1101 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause3835 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v5 v7
  · exact clause2387 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause3836 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v2 v4
  · exact clause2390 P h v0 hp v1 v3 v4 v5

private theorem clause3838 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v8
  · exact clause2437 P h v0 v1 v2 v3 hp v4 v5 v7 v8 v9

private theorem clause3839 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v2 v4
  · exact clause2458 P h v0 hp v1 v3 v4 v5

private theorem clause3842 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v8
  · exact clause2589 P h v0 v1 v2 hp v3 v4 v5 v7 v8

private theorem clause3846 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v9 v11
  · exact clause2688 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause3847 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v8 v10
  · exact clause2689 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause3855 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v7 v9
  · exact clause2785 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause3858 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v7 v9
  · exact clause2808 P h v0 v1 v2 v3 hp v4 v5 v6 v8 v9

private theorem clause3859 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v8
  · exact clause3197 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause3861 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v7
  · exact clause3238 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause3863 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v8
  · exact clause3301 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause3864 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v7 v8
  · exact clause3307 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause3865 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v8 v9
  · exact clause3308 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause3867 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v5 v6
  · exact clause3440 P h v0 v1 hp v2 v3 v4 v5

private theorem clause3868 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v7
  · exact clause3453 P h v0 v1 v2 hp v3 v4 v5 v6 v8

private theorem clause3870 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v4 v5
  · exact clause3457 P h v0 hp v1 v2 v3 v4

private theorem clause3871 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v8
  · exact clause3469 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause3872 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v8
  · exact clause3475 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause3881 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v7
  · exact clause3540 P h v0 v1 v2 hp v3 v4 v5 v6 v8

private theorem clause3886 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v7 v8
  · exact clause3552 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause3888 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v4 v6
  · exact clause3559 P h v0 v1 hp v2 v3 v5 v6

private theorem clause3893 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v7 v9
  · exact clause3582 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause3899 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v7 v9
  · exact clause3609 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause3901 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v5 v7
  · exact clause3614 P h v0 v1 v2 hp v3 v4 v6 v7

private theorem clause3902 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v5 v6
  · exact clause3615 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause3904 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v7
  · exact clause3618 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause3905 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v3 v4
  · exact clause3620 P h v0 hp v1 v2 v3 v4 v5

private theorem clause3906 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v5 v6
  · exact clause3645 P h v0 v1 hp v2 v3 v4 v5

private theorem clause3907 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v3 v5
  · exact clause3661 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause3908 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v4 v6
  · exact clause3662 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause3909 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v7 v8
  · exact clause3665 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v9

private theorem clause3916 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v7 v8
  · exact clause3712 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause3923 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause125 P h hp v6 v7
  · exact clause3738 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause3937 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v4 v5
  · exact clause3153 P h v0 hp v1 v2 v3 v4 v5

private theorem clause3938 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v3 v5
  · exact clause3158 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3939 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v5 v7
  · exact clause3160 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause3940 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v4 v6
  · exact clause3161 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause3941 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v5 v7
  · exact clause3162 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause3947 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v6 v8
  · exact clause3256 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9

private theorem clause3948 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v8 v10
  · exact clause3257 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause3949 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v8 v10
  · exact clause3258 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause3956 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v4 v5
  · exact clause3442 P h v0 v1 hp v2 v3 v4

private theorem clause3957 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v3 v4
  · exact clause3459 P h v0 hp v1 v2 v3

private theorem clause3965 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v6 v7
  · exact clause3544 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause3966 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v6 v7
  · exact clause3549 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause3967 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v6 v7
  · exact clause3554 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause3969 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v4 v6
  · exact clause3567 P h v0 v1 hp v2 v3 v5 v6

private theorem clause3974 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v7 v9
  · exact clause3575 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause3975 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v6 v8
  · exact clause3578 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause3976 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v5 v6
  · exact clause3585 P h v0 v1 v2 hp v3 v4 v5 v7

private theorem clause3980 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v6 v8
  · exact clause3597 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause3985 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause126 P h hp v5 v6
  · exact clause3692 P h v0 v1 hp v2 v3 v4 v5 v7

private theorem clause4025 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause833 P h v0 v1 v2 hp v3 v4 v5
  · exact clause3459 P h v2 hp v3 v5 v6

private theorem clause4028 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause839 P h v0 v1 hp v2 v3 v4 v6 v7 v8
  · exact clause1089 P h hp v5 v6 v8

private theorem clause4030 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2350 P h v0 v1 hp v3 v4 v5
  · exact clause1089 P h hp v2 v3 v5

private theorem clause4032 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2353 P h v0 v1 hp v3 v4 v5
  · exact clause1089 P h hp v2 v3 v5

private theorem clause4033 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2354 P h v0 v1 hp v2 v3 v5 v6 v7
  · exact clause1089 P h hp v4 v5 v7

private theorem clause4034 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2355 P h v0 v1 hp v2 v3 v5 v6 v7
  · exact clause1089 P h hp v4 v5 v7

private theorem clause4035 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2359 P h v0 v1 v2 hp v3 v5 v6 v7 v8
  · exact clause1089 P h hp v4 v5 v7

private theorem clause4036 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2362 P h v0 v1 hp v2 v4 v5 v6
  · exact clause1089 P h hp v3 v4 v6

private theorem clause4037 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2366 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9
  · exact clause1089 P h hp v5 v6 v8

private theorem clause4040 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2389 P h v0 hp v2 v3 v4 v5
  · exact clause1089 P h hp v1 v2 v4

private theorem clause4041 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2411 P h v0 v1 hp v2 v3 v5 v6 v7
  · exact clause1089 P h hp v4 v5 v7

private theorem clause4046 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2456 P h v0 hp v2 v3 v4 v5
  · exact clause1089 P h hp v1 v2 v4

private theorem clause4052 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v4 v6
  · exact clause2610 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause4059 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v0 v2
  · exact clause2931 P h hp v0 v1 v2

private theorem clause4065 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v2 v3
  · exact clause3439 P h v0 hp v1 v2

private theorem clause4068 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v5 v6
  · exact clause3523 P h v0 v1 v2 hp v3 v4 v5

private theorem clause4069 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v5 v6
  · exact clause3526 P h v0 v1 v2 hp v3 v4 v5

private theorem clause4070 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v5 v6
  · exact clause3529 P h v0 v1 v2 hp v3 v4 v5

private theorem clause4071 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v5 v6
  · exact clause3532 P h v0 v1 v2 hp v3 v4 v5

private theorem clause4074 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v5 v6
  · exact clause3557 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4076 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v4 v6
  · exact clause3571 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4079 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v4 v5
  · exact clause3595 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause4080 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v6 v7
  · exact clause3596 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause4082 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v5 v7
  · exact clause3601 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause4083 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v4 v6
  · exact clause3603 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4089 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2932 P h hp v4 v5
  · exact clause3690 P h v0 v1 v2 hp v3 v4 v6

private theorem clause4093 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v4 v6
  · exact clause2590 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause4094 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v5 v6
  · exact clause2707 P h v0 v1 v2 hp v3 v4 v5 v7

private theorem clause4095 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v5 v6
  · exact clause2713 P h v0 v1 v2 hp v3 v4 v5 v7

private theorem clause4097 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v0 v2
  · exact clause2942 P h hp v0 v1 v2

private theorem clause4100 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v2 v3
  · exact clause3439 P h v0 hp v1 v2

private theorem clause4101 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v5 v6
  · exact clause3523 P h v0 v1 v2 hp v3 v4 v5

private theorem clause4102 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v5 v6
  · exact clause3526 P h v0 v1 v2 hp v3 v4 v5

private theorem clause4103 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v5 v6
  · exact clause3529 P h v0 v1 v2 hp v3 v4 v5

private theorem clause4104 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2933 P h hp v5 v6
  · exact clause3532 P h v0 v1 v2 hp v3 v4 v5

private theorem clause4125 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause2971 P h hp v0 v1 v2
  · exact clause2930 P h hp v0 v1 v2

private theorem clause4134 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3329 P h v0 v1 hp v2 v3 v5 v6 v7 v8
  · exact clause1089 P h hp v4 v5 v7

private theorem clause4135 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3419 P h v0 v1 hp v2 v3 v4 v6 v7 v8 v9
  · exact clause1089 P h hp v5 v6 v8

private theorem clause4137 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3476 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause1089 P h hp v3 v4 v5

private theorem clause4146 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3772 P h v0 v1 hp v2 v3 v4 v6 v7 v8 v9
  · exact clause1089 P h hp v5 v6 v8

private theorem clause4149 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3789 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause1089 P h hp v6 v7 v8

private theorem clause4150 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3807 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9
  · exact clause1089 P h hp v6 v7 v8

private theorem clause4151 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3809 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9
  · exact clause1089 P h hp v6 v7 v8

private theorem clause4152 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3814 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9 v10
  · exact clause1089 P h hp v6 v7 v9

private theorem clause4153 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3817 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9 v10
  · exact clause1089 P h hp v6 v7 v9

private theorem clause4154 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3828 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause1089 P h hp v5 v6 v8

private theorem clause4157 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause3831 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause1089 P h hp v5 v6 v8

private theorem clause4161 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause813 P h v2 v4 hp v5 v6 v8 v9
  · exact clause3948 P h v0 v1 v3 v4 hp v5 v6 v7 v8 v9 v10 v11

private theorem clause4171 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause813 P h v0 v1 hp v2 v3 v5 v6
  · exact clause4157 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause4177 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause1232 P h v0 v1 v3 v4 v5 hp v6 v8 v9 v10 v11
  · exact clause3923 P h v2 v4 v5 hp v6 v7 v8 v10

private theorem clause4180 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2345 P h v0 v1 v2 hp v5 v6 v7
  · exact clause4135 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4182 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2393 P h v1 v2 hp v5 v6 v7 v8
  · exact clause827 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause4183 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2393 P h v2 v3 hp v6 v7 v8 v9
  · exact clause838 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause4193 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 5 3 7 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2433 P h v0 v1 v2 v3 v4 hp v6 v8 v9 v10 v11
  · exact clause3834 P h v2 v4 v5 hp v7 v8 v9 v10

private theorem clause4197 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2453 P h v0 v1 hp v5 v6 v7 v8
  · exact clause2189 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause4200 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2453 P h v0 v1 hp v4 v5 v6 v7
  · exact clause3834 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause4203 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2459 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause814 P h v1 v2 hp v3 v4 v5 v6

private theorem clause4207 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2459 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause4146 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4214 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2460 P h v3 v4 hp v8 v9 v10 v11
  · exact clause3669 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11

private theorem clause4215 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2460 P h v2 v3 hp v7 v8 v9 v10
  · exact clause3672 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10

private theorem clause4216 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2460 P h v1 v2 hp v5 v6 v7 v8
  · exact clause3859 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4218 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause2460 P h v1 v2 hp v5 v6 v7 v8
  · exact clause3863 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4221 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3167 P h v0 v1 v2 hp v3 v4 v6 v7
  · exact clause4036 P h v0 v1 hp v5 v6 v7 v8

private theorem clause4233 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3631 P h v2 hp v3 v7
  · exact clause3923 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause4234 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3646 P h v2 hp v3 v5 v7
  · exact clause826 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause4240 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3646 P h v2 hp v3 v4 v7
  · exact clause2415 P h v0 v1 v2 hp v4 v5 v6

private theorem clause4241 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3646 P h v2 hp v3 v6 v9
  · exact clause3833 P h v0 v1 hp v3 v4 v5 v6 v7 v8

private theorem clause4242 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3646 P h v2 hp v3 v5 v8
  · exact clause3834 P h v0 v1 v2 hp v4 v5 v6 v7

private theorem clause4245 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3646 P h v2 hp v3 v6 v9
  · exact clause3863 P h v0 v1 v2 hp v4 v5 v6 v7 v8

private theorem clause4246 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3646 P h v4 hp v5 v8 v10
  · exact clause3865 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9

private theorem clause4247 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3675 P h v2 hp v3 v5 v7
  · exact clause827 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause4248 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3675 P h v3 hp v4 v6 v8
  · exact clause838 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause4254 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3675 P h v2 hp v3 v6 v9
  · exact clause4028 P h v0 v1 hp v3 v4 v5 v6 v7 v8

private theorem clause4255 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3675 P h v2 hp v3 v5 v8
  · exact clause4034 P h v0 v1 v2 hp v4 v5 v6 v7

private theorem clause4257 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3675 P h v3 hp v4 v6 v9
  · exact clause4037 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9

private theorem clause4259 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3679 P h v2 v4 hp v7 v9
  · exact clause838 P h v0 v1 v3 v4 hp v5 v6 v7 v8

private theorem clause4264 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3679 P h v1 v3 hp v7 v10
  · exact clause4028 P h v0 v2 hp v4 v5 v6 v7 v8 v9

private theorem clause4281 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3770 P h v2 v4 v5 hp v6 v7 v8
  · exact clause1215 P h v0 v1 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause4282 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3770 P h v0 v1 v2 hp v3 v4 v5
  · exact clause2391 P h v1 v2 hp v4 v5 v6 v7

private theorem clause4283 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3770 P h v0 v1 v2 hp v3 v5 v6
  · exact clause3939 P h v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4284 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3770 P h v1 v3 v4 hp v5 v7 v8
  · exact clause3974 P h v0 v2 v3 v4 hp v5 v6 v7 v8 v9

private theorem clause4294 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3790 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause4149 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4301 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3846 P h v0 v1 v3 v4 v5 hp v6 v7 v8 v9 v10 v11
  · exact clause826 P h v2 v4 v5 hp v6 v7 v9 v10

private theorem clause4302 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3847 P h v0 v2 v3 v4 hp v5 v6 v7 v8 v9 v10
  · exact clause837 P h v0 v1 v3 v4 hp v5 v6 v8 v9

private theorem clause4304 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3861 P h v0 v1 v2 hp v5 v6 v7 v9
  · exact clause2415 P h v2 v3 v4 hp v7 v8 v9

private theorem clause4305 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3861 P h v0 v1 v2 hp v5 v6 v7 v9
  · exact clause3835 P h v2 v3 v4 hp v6 v7 v8 v9

private theorem clause4307 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3864 P h v0 v1 v2 hp v5 v6 v7 v8 v10
  · exact clause3835 P h v1 v3 v4 hp v7 v8 v9 v10

private theorem clause4311 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3893 P h v0 v2 v3 v4 hp v5 v6 v7 v8 v9
  · exact clause3923 P h v1 v3 v4 hp v5 v6 v7 v9

private theorem clause4315 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause3899 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9
  · exact clause3834 P h v1 v3 v4 hp v6 v7 v8 v9

private theorem clause4324 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause4033 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause814 P h v1 v2 hp v3 v4 v6 v7

private theorem clause4330 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause4041 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause4150 P h v0 v1 v2 hp v3 v4 v5 v6 v8 v9

private theorem clause4331 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause4041 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause4151 P h v0 v1 v2 hp v3 v4 v5 v6 v8 v9

private theorem clause4332 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause4041 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause4152 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause4333 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause4041 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause4153 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause4338 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause4134 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause2461 P h v0 v1 v2 hp v4 v5 v6 v7

private theorem clause4341 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause2376 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9
  · exact clause1223 P h v0 v1 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause4345 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause2452 P h v2 hp v7 v8 v9 v10
  · exact clause3671 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause4346 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause2452 P h v0 hp v6 v7 v8 v9
  · exact clause3673 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4362 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause3855 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause2184 P h v0 hp v3 v4 v5

private theorem clause4370 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause3941 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause3940 P h hp v1 v2 v3 v4 v5 v6 v7

private theorem clause4372 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause3949 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause2167 P h v0 v1 hp v4 v5 v6

private theorem clause4374 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause3980 P h v0 v1 v2 hp v4 v5 v6 v7 v8
  · exact clause3975 P h v0 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4377 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4030 P h v0 hp v3 v4 v5 v6
  · exact clause2175 P h hp v1 v2 v3

private theorem clause4379 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4030 P h v0 hp v4 v5 v6 v7
  · exact clause3753 P h v0 hp v1 v2 v3 v4 v5

private theorem clause4380 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4030 P h v0 hp v4 v5 v6 v7
  · exact clause4154 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4381 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4030 P h v1 hp v5 v6 v7 v8
  · exact clause4254 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4384 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4032 P h v0 hp v3 v4 v5 v6
  · exact clause2175 P h hp v1 v2 v3

private theorem clause4386 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4032 P h v0 hp v4 v5 v6 v7
  · exact clause3753 P h v0 hp v1 v2 v3 v4 v5

private theorem clause4387 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4032 P h v0 hp v4 v5 v6 v7
  · exact clause4221 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause4390 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4035 P h v0 v1 hp v3 v4 v5 v6 v7 v8
  · exact clause4257 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause4391 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4161 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause2167 P h v0 v1 hp v4 v5 v6

private theorem clause4395 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4177 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause4193 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10

private theorem clause4397 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4182 P h v0 hp v1 v2 v3 v5 v6 v7 v8
  · exact clause2175 P h hp v2 v3 v4

private theorem clause4399 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4183 P h v0 v1 hp v3 v4 v5 v7 v8 v9 v10
  · exact clause4264 P h v0 v2 hp v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause4404 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4203 P h v0 hp v1 v2 v3 v5 v6 v7 v8
  · exact clause4330 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4406 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4207 P h v0 hp v1 v2 v4 v5 v6 v7 v8
  · exact clause4332 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4412 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4214 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause4197 P h v2 hp v3 v5 v6 v7 v8 v9 v10

private theorem clause4413 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4215 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause4197 P h v0 hp v2 v4 v5 v6 v7 v8 v9

private theorem clause4416 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4216 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause4200 P h v0 hp v1 v3 v4 v5 v6 v7

private theorem clause4419 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4218 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause4200 P h v0 hp v1 v3 v4 v5 v6 v7

private theorem clause4426 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4233 P h v0 hp v1 v2 v3 v4 v6 v7
  · exact clause2394 P h v0 hp v1 v4 v5 v6 v7

private theorem clause4427 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4233 P h v0 hp v1 v2 v3 v4 v6 v7
  · exact clause4200 P h v0 hp v1 v3 v4 v5 v6 v7

private theorem clause4428 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4234 P h v0 hp v1 v2 v3 v5 v6 v7
  · exact clause2175 P h hp v2 v3 v4

private theorem clause4438 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4240 P h v0 hp v1 v2 v5 v6 v7 v8
  · exact clause2175 P h hp v2 v3 v4

private theorem clause4441 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4240 P h v1 hp v2 v3 v6 v7 v8 v9
  · exact clause4241 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4445 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4245 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause4242 P h v0 hp v1 v2 v4 v5 v6 v7 v8

private theorem clause4446 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4246 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause2183 P h v0 v2 hp v4 v5 v6

private theorem clause4448 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4247 P h v0 hp v1 v2 v3 v5 v6 v7
  · exact clause2175 P h hp v2 v3 v4

private theorem clause4449 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4247 P h v2 hp v4 v5 v6 v8 v9 v11
  · exact clause4080 P h v0 v1 v3 hp v5 v6 v7 v10 v11

private theorem clause4452 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4248 P h v0 v1 hp v2 v3 v4 v6 v7 v9
  · exact clause4254 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4453 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4255 P h v0 hp v1 v2 v4 v5 v6 v7 v8
  · exact clause2175 P h hp v2 v3 v4

private theorem clause4457 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4259 P h v0 v1 v2 hp v3 v4 v5 v7 v8 v9
  · exact clause2184 P h v0 hp v4 v5 v6

private theorem clause4464 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4281 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9
  · exact clause1223 P h v0 v1 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause4465 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4282 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause2392 P h hp v1 v3 v4 v5 v6

private theorem clause4467 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4283 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause3940 P h hp v1 v2 v3 v4 v5 v6 v7

private theorem clause4468 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4284 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause3975 P h v0 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4475 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4294 P h v0 hp v1 v2 v3 v4 v5 v7 v8
  · exact clause4180 P h v0 hp v1 v2 v4 v5 v6 v7 v8

private theorem clause4476 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4294 P h v0 hp v1 v2 v3 v4 v5 v7 v8
  · exact clause4333 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4480 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4301 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause2175 P h hp v5 v6 v7

private theorem clause4481 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4302 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause2184 P h v0 hp v4 v5 v6

private theorem clause4482 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4304 P h v0 v1 v2 hp v3 v5 v6 v7 v8 v9
  · exact clause2167 P h v0 v1 hp v4 v5 v6

private theorem clause4483 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4305 P h v0 v1 v2 hp v3 v5 v6 v7 v8 v9
  · exact clause2167 P h v0 v1 hp v4 v5 v6

private theorem clause4485 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4307 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause2183 P h v0 v2 hp v4 v5 v6

private theorem clause4489 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4311 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause4315 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4491 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4324 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause4331 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4493 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause4338 P h v0 hp v1 v4 v5 v6 v7 v8
  · exact clause2175 P h hp v2 v3 v4

private theorem clause4508 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3836 P h hp v2 v3 v4 v5 v6
  · exact clause4426 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause4510 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3838 P h v0 v1 hp v2 v4 v5 v6 v7 v8 v9
  · exact clause4395 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4511 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3839 P h hp v2 v3 v4 v5 v6
  · exact clause4416 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause4512 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3839 P h hp v2 v3 v4 v5 v6
  · exact clause4419 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause4513 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3839 P h hp v2 v3 v4 v5 v6
  · exact clause4427 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause4514 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3858 P h v0 v1 hp v2 v4 v5 v6 v7 v8 v9
  · exact clause4480 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4516 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3871 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9
  · exact clause4445 P h hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4518 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3872 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9
  · exact clause4445 P h hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4520 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause3901 P h v0 hp v1 v3 v4 v5 v6 v7
  · exact clause4489 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause4524 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4040 P h hp v3 v4 v5 v6 v7
  · exact clause4397 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4526 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4040 P h hp v5 v6 v7 v8 v9
  · exact clause4399 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4528 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4040 P h hp v2 v3 v4 v5 v6
  · exact clause4465 P h hp v0 v1 v3 v4 v5 v6

private theorem clause4532 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4046 P h hp v3 v4 v5 v6 v7
  · exact clause4404 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4533 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4046 P h hp v3 v4 v5 v6 v7
  · exact clause4406 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4535 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4046 P h hp v3 v4 v5 v6 v7
  · exact clause4493 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4540 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4082 P h v0 v1 hp v2 v4 v6 v8 v9 v10
  · exact clause4457 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v10

private theorem clause4541 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4083 P h v1 hp v2 v4 v6 v8 v9 v10
  · exact clause4449 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause4543 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4341 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause4464 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause4547 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4345 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause4412 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4548 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4346 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause4413 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4551 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4362 P h v0 hp v1 v3 v4 v5 v6 v7 v8
  · exact clause4481 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4552 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4370 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause4467 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause4553 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4372 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause4391 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause4554 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4374 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause4468 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause4556 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4377 P h hp v1 v2 v3 v4 v5 v6
  · exact clause4448 P h hp v0 v1 v2 v3 v4 v5 v7

private theorem clause4559 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4379 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause4475 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4560 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4380 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause4171 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4561 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4381 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause4452 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4564 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4384 P h hp v1 v2 v3 v4 v5 v6
  · exact clause4453 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4566 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4386 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause4476 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4567 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4387 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause4491 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause4568 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4438 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause4428 P h hp v0 v1 v2 v3 v4 v5 v7

private theorem clause4571 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4441 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause4445 P h hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause4572 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4482 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause3916 P h v0 v1 hp v2 v3 v4 v5 v6 v8 v9

private theorem clause4573 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4483 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause3916 P h v0 v1 hp v2 v3 v4 v5 v6 v8 v9

private theorem clause4574 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause4485 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause4446 P h v0 hp v1 v2 v3 v4 v5 v6 v8 v9

private theorem clause4587 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4052 P h v0 v1 v2 v3 v4 hp v5
  · exact clause831 P h v0 v2 v3 hp

private theorem clause4588 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4076 P h v0 v1 v2 v3 v5 hp v6 v7
  · exact clause831 P h v0 v3 v4 hp

private theorem clause4590 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4511 P h v1 v3 v4 v5 hp v6 v7
  · exact clause831 P h v0 v2 v3 hp

private theorem clause4591 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4514 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8
  · exact clause831 P h v0 v4 v5 hp

private theorem clause4594 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4568 P h v1 v2 v3 v4 v5 hp v6 v7
  · exact clause831 P h v0 v2 v3 hp

private theorem clause4595 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause830 P h v0 v2 v3 hp
  · exact clause1167 P h v0 v1 v2 hp v4 v5

private theorem clause4597 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4510 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause1168 P h v0 v1 v2 v4 hp v7 v8

private theorem clause4599 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause830 P h v0 v3 v4 hp
  · exact clause3648 P h v1 v2 v3 v5 hp v6 v7

private theorem clause4600 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4511 P h v1 v3 v4 v5 hp v6 v7
  · exact clause3648 P h v0 v1 v2 v5 hp v6 v7

private theorem clause4601 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4512 P h v1 v3 v4 v5 hp v6 v7
  · exact clause3648 P h v0 v1 v2 v5 hp v6 v7

private theorem clause4603 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4547 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause3648 P h v1 v2 v3 v6 hp v7 v8

private theorem clause4605 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4516 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause3649 P h v0 v1 v2 v3 v6 hp v7 v8

private theorem clause4606 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4568 P h v2 v3 v4 v5 v6 hp v7 v8
  · exact clause3649 P h v0 v1 v2 v3 v6 hp v7 v8

private theorem clause4607 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause830 P h v0 v3 v4 hp
  · exact clause3842 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause4611 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4520 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause3888 P h v0 v1 v3 v4 v5 hp v6

private theorem clause4613 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause830 P h v0 v3 v4 hp
  · exact clause3907 P h v1 v2 v3 v5 hp v6 v7

private theorem clause4614 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4511 P h v1 v3 v4 v5 hp v6 v7
  · exact clause3907 P h v0 v1 v2 v5 hp v6 v7

private theorem clause4615 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4512 P h v1 v3 v4 v5 hp v6 v7
  · exact clause3907 P h v0 v1 v2 v5 hp v6 v7

private theorem clause4617 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4548 P h v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause3907 P h v0 v2 v3 v6 hp v7 v8

private theorem clause4619 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4518 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause3908 P h v0 v1 v2 v3 v6 hp v7 v8

private theorem clause4620 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4568 P h v2 v3 v4 v5 v6 hp v7 v8
  · exact clause3908 P h v0 v1 v2 v3 v6 hp v7 v8

private theorem clause4622 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4551 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause4093 P h v0 v1 v3 v4 v5 hp v7

private theorem clause4625 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4513 P h v0 v1 v2 v3 hp v4 v5
  · exact clause4508 P h v0 v1 v2 v3 hp v4 v5

private theorem clause4628 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4535 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause4524 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause4630 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause2463 P h v0 v1 v2 v4 hp v8 v9
  · exact clause4526 P h v0 v2 v3 v4 v5 v6 v7 hp v8 v9

private theorem clause4632 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4532 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause4528 P h v0 v1 v3 v4 hp v5 v6

private theorem clause4633 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4533 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause4528 P h v0 v1 v3 v4 hp v5 v6

private theorem clause4637 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4076 P h v0 v1 v2 v4 v6 hp v8 v9
  · exact clause4540 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9

private theorem clause4638 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause830 P h v0 v4 v5 hp
  · exact clause4541 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9

private theorem clause4640 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause1177 P h v0 v1 v2 v4 hp v6 v7
  · exact clause4543 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause4641 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3938 P h v0 v1 v2 v3 hp v4 v5
  · exact clause4552 P h v0 v1 v2 v3 hp v4 v5

private theorem clause4642 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3947 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause4553 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause4643 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3969 P h v0 v1 v3 v4 v5 hp v6
  · exact clause4554 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause4645 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4564 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause4556 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause4647 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4566 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause4559 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause4649 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4567 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause4560 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause4650 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4390 P h v0 v1 v2 v3 v5 v6 hp v7 v8
  · exact clause4561 P h v0 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause4652 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4572 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause4573 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause4653 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause4571 P h v0 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause4574 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause4655 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3066 P h hp v3 v5
  · exact clause4597 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4656 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3066 P h hp v2 v4
  · exact clause4611 P h v0 v1 hp v2 v3 v4 v5

private theorem clause4657 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3066 P h hp v0 v2
  · exact clause4625 P h hp v0 v1 v2 v3 v4

private theorem clause4658 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3066 P h hp v2 v5
  · exact clause4652 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause4659 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3484 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause4599 P h v0 v1 hp v3 v4 v6 v7 v8

private theorem clause4660 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3491 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause4599 P h v0 v1 hp v3 v4 v6 v7 v8

private theorem clause4661 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3498 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause4590 P h v0 hp v3 v4 v5 v6 v7 v8

private theorem clause4662 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3498 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause4594 P h v0 hp v3 v4 v5 v6 v7 v8

private theorem clause4663 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3504 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause4601 P h v1 hp v3 v4 v5 v6 v7 v8

private theorem clause4664 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3504 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause4653 P h v0 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4665 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3513 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause4615 P h v1 hp v3 v4 v5 v6 v7 v8

private theorem clause4666 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3622 P h v0 v1 hp v2 v4 v6
  · exact clause3906 P h v0 v1 hp v2 v3 v4 v5

private theorem clause4669 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3622 P h v0 v1 hp v2 v5 v7
  · exact clause4614 P h v0 hp v2 v3 v4 v5 v6 v7

private theorem clause4670 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3622 P h v0 v1 hp v2 v5 v7
  · exact clause4615 P h v0 hp v2 v3 v4 v5 v6 v7

private theorem clause4671 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3625 P h v0 v1 hp v2 v4 v6
  · exact clause3906 P h v0 v1 hp v2 v3 v4 v5

private theorem clause4674 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3625 P h v0 v1 hp v2 v5 v7
  · exact clause4619 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause4675 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3625 P h v0 v1 hp v2 v5 v7
  · exact clause4620 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause4676 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v3 v6
  · exact clause3714 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4677 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v3 v6
  · exact clause3716 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4680 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v2 v4
  · exact clause3985 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause4681 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v0 v3
  · exact clause4628 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4683 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v3 v6
  · exact clause4630 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4686 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v3 v6
  · exact clause4637 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4687 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v3 v6
  · exact clause4638 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4689 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v0 v3
  · exact clause4645 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4690 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3628 P h hp v2 v5
  · exact clause4650 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause4696 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3867 P h v1 v2 hp v3 v4 v5 v6
  · exact clause3652 P h v0 v1 v2 hp v3 v5 v7

private theorem clause4697 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3867 P h v1 v2 hp v3 v4 v5 v6
  · exact clause3653 P h v0 v1 v2 hp v3 v5 v7

private theorem clause4698 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3867 P h v1 v2 hp v3 v5 v6 v7
  · exact clause4599 P h v0 v1 hp v3 v4 v6 v7 v8

private theorem clause4699 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3867 P h v1 v2 hp v3 v5 v6 v7
  · exact clause4603 P h v0 v1 hp v3 v4 v5 v6 v7 v8

private theorem clause4706 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3870 P h v1 hp v2 v4 v5 v6
  · exact clause4600 P h v0 hp v2 v3 v4 v5 v6 v7

private theorem clause4707 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3870 P h v1 hp v2 v4 v5 v6
  · exact clause4601 P h v0 hp v2 v3 v4 v5 v6 v7

private theorem clause4708 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3870 P h v1 hp v2 v4 v5 v6
  · exact clause4605 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause4709 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3870 P h v1 hp v2 v4 v5 v6
  · exact clause4606 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause4710 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3886 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause4591 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause4711 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3902 P h v1 v2 hp v3 v4 v5 v6
  · exact clause3647 P h v0 v1 v2 hp v3 v5 v7

private theorem clause4712 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3902 P h v1 v2 hp v3 v5 v6 v7
  · exact clause3909 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause4713 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3902 P h v1 v2 hp v3 v5 v6 v7
  · exact clause4613 P h v0 v1 hp v3 v4 v6 v7 v8

private theorem clause4714 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3902 P h v0 v1 hp v2 v4 v5 v6
  · exact clause4617 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause4715 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3904 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause4622 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause4716 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause3937 P h v0 hp v1 v2 v3 v4
  · exact clause3630 P h hp v1 v3

private theorem clause4722 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause4632 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3630 P h hp v0 v3

private theorem clause4723 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause4633 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3630 P h hp v0 v3

private theorem clause4725 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause4640 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause3630 P h hp v3 v4

private theorem clause4726 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause4641 P h hp v0 v1 v2 v3 v4
  · exact clause3630 P h hp v0 v2

private theorem clause4727 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause4642 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause3630 P h hp v2 v5

private theorem clause4728 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause4643 P h v0 v1 hp v2 v3 v4 v5
  · exact clause3630 P h hp v2 v4

private theorem clause4729 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause4647 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3630 P h hp v0 v3

private theorem clause4730 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause4649 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3630 P h hp v0 v3

private theorem clause4732 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4137 P h v1 v2 v3 v4 v5 v6 hp
  · exact clause3691 P h v0 v1 v2 v3 v5 hp

private theorem clause4733 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4687 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause3691 P h v0 v1 v2 v3 v6 hp

private theorem clause4734 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4095 P h v0 v1 v2 v3 v4 v5 v7 hp
  · exact clause3881 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4735 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4680 P h v1 v2 v3 v4 v5 v6 hp
  · exact clause3976 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4736 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4074 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4089 P h v0 v1 v2 v3 v5 v6 hp

private theorem clause4741 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4079 P h v0 v1 v2 v3 v5 v6 hp
  · exact clause4588 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4742 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause3905 P h v0 v1 v2 v3 v4 hp
  · exact clause4657 P h v1 v2 v3 v4 hp

private theorem clause4743 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4655 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4657 P h v3 v4 v5 v6 hp

private theorem clause4744 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4658 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4657 P h v2 v4 v5 v6 hp

private theorem clause4745 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4595 P h v0 v1 v3 v4 v7 hp
  · exact clause4659 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4746 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4595 P h v0 v1 v3 v4 v7 hp
  · exact clause4660 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4747 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4662 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause4661 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4748 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4664 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause4663 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4749 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause3517 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4665 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4750 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4671 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4666 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4752 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4675 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4669 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4753 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4674 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4670 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4754 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4677 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4676 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4758 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4689 P h v0 v1 v2 v3 v4 hp
  · exact clause4681 P h v0 v1 v2 v3 v4 hp

private theorem clause4760 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4690 P h v0 v1 v3 v4 v5 v6 v7 hp
  · exact clause4683 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4761 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4079 P h v0 v1 v2 v3 v5 v7 hp
  · exact clause4686 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4763 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4697 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4696 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4764 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4595 P h v0 v1 v3 v4 v7 hp
  · exact clause4698 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4765 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause3868 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause4699 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4769 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4709 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4706 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4770 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4708 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4707 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4771 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4094 P h v0 v1 v2 v3 v4 v5 v7 hp
  · exact clause4712 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4772 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4711 P h v0 v1 v2 v3 v5 v6 v7 hp
  · exact clause4713 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4773 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4711 P h v0 v1 v2 v3 v5 v6 v7 hp
  · exact clause4714 P h v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause4777 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4730 P h v0 v1 v2 v3 v4 hp
  · exact clause4722 P h v0 v1 v2 v3 v4 hp

private theorem clause4779 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4729 P h v0 v1 v2 v3 v4 hp
  · exact clause4723 P h v0 v1 v2 v3 v4 hp

private theorem clause4781 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4725 P h v0 v1 v2 v3 v5 v6 hp
  · exact clause4726 P h v3 v4 v5 v6 hp

private theorem clause4782 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause4727 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4726 P h v2 v4 v5 v6 hp

private theorem clause4783 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4097 P h v3 v4 hp
  · exact clause3956 P h v0 v1 v2 v3 v4 hp

private theorem clause4784 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4732 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause3957 P h v2 v3 v4 v5 hp

private theorem clause4785 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4758 P h v1 v2 v3 v4 hp
  · exact clause3957 P h v0 v1 v3 v4 hp

private theorem clause4786 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4760 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause3957 P h v2 v3 v5 v6 hp

private theorem clause4787 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4097 P h v5 v6 hp
  · exact clause3965 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4788 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4758 P h v3 v4 v5 v6 hp
  · exact clause3966 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4789 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4758 P h v3 v4 v5 v6 hp
  · exact clause3967 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4795 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4715 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4059 P h v4 v5 hp

private theorem clause4796 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4734 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4059 P h v5 v6 hp

private theorem clause4797 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4745 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4059 P h v5 v6 hp

private theorem clause4798 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4750 P h v0 v1 v2 v3 v4 hp
  · exact clause4059 P h v3 v4 hp

private theorem clause4799 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4763 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4059 P h v4 v5 hp

private theorem clause4800 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4764 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4059 P h v5 v6 hp

private theorem clause4801 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4765 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4059 P h v5 v6 hp

private theorem clause4802 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4771 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4059 P h v5 v6 hp

private theorem clause4803 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4772 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4059 P h v5 v6 hp

private theorem clause4804 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4773 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4059 P h v5 v6 hp

private theorem clause4806 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4100 P h v0 v1 v2 hp
  · exact clause4065 P h v0 v1 v2 hp

private theorem clause4808 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4101 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4068 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4810 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4102 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4069 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4812 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4103 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4070 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4814 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4104 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4071 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4815 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4607 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4125 P h v5 v6 hp

private theorem clause4816 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4656 P h v0 v1 v2 v3 v4 hp
  · exact clause4125 P h v3 v4 hp

private theorem clause4817 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4710 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4125 P h v5 v6 hp

private theorem clause4818 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4742 P h v0 v1 v2 v3 hp
  · exact clause4125 P h v2 v3 hp

private theorem clause4819 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4743 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4125 P h v4 v5 hp

private theorem clause4820 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4744 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4125 P h v4 v5 hp

private theorem clause4821 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4746 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4125 P h v5 v6 hp

private theorem clause4822 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4747 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4125 P h v5 v6 hp

private theorem clause4823 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4748 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4125 P h v5 v6 hp

private theorem clause4824 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4749 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause4125 P h v5 v6 hp

private theorem clause4826 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4752 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4125 P h v4 v5 hp

private theorem clause4827 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4753 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4125 P h v4 v5 hp

private theorem clause4830 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4769 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4125 P h v4 v5 hp

private theorem clause4831 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4770 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause4125 P h v4 v5 hp

private theorem clause4832 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4097 P h v4 v5 hp
  · exact clause4587 P h v0 v1 v2 v3 v4 hp

private theorem clause4833 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4777 P h v1 v2 v3 v4 hp
  · exact clause4716 P h v0 v1 v3 v4 hp

private theorem clause4834 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4779 P h v1 v2 v3 v4 hp
  · exact clause4716 P h v0 v1 v3 v4 hp

private theorem clause4835 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4777 P h v2 v3 v4 v5 hp
  · exact clause4728 P h v0 v1 v2 v4 v5 hp

private theorem clause4836 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4779 P h v2 v3 v4 v5 hp
  · exact clause4728 P h v0 v1 v2 v4 v5 hp

private theorem clause4837 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4097 P h v5 v6 hp
  · exact clause4733 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4838 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4097 P h v4 v5 hp
  · exact clause4735 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4839 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4097 P h v5 v6 hp
  · exact clause4736 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4840 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4097 P h v5 v6 hp
  · exact clause4741 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4841 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4097 P h v5 v6 hp
  · exact clause4761 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause4842 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4777 P h v3 v4 v5 v6 hp
  · exact clause4781 P h v0 v1 v2 v3 v5 v6 hp

private theorem clause4843 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4779 P h v3 v4 v5 v6 hp
  · exact clause4781 P h v0 v1 v2 v3 v5 v6 hp

private theorem clause4844 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause4777 P h v2 v3 v4 v5 hp
  · exact clause4782 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause4845 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause61 P h v1 v2 v3 hp v4 v0
  · exact clause4819 P h hp v0 v1 v2 v4 v5

private theorem clause4846 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause61 P h v1 v2 v3 hp v4 v0
  · exact clause4843 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4847 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause63 P h v1 v2 v3 hp v4 v0
  · exact clause4787 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4848 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause63 P h v1 v2 v3 hp v4 v0
  · exact clause4795 P h hp v1 v2 v3 v4 v5

private theorem clause4849 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause956 P h hp v0 v1 v2 v3 v4
  · exact clause4808 P h hp v0 v1 v2 v3 v4

private theorem clause4850 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause957 P h hp v0 v1 v2 v3 v4
  · exact clause3506 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4851 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause957 P h hp v0 v1 v2 v3 v4
  · exact clause4823 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4852 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause3480 P h hp v0 v1 v2 v3 v4
  · exact clause4812 P h hp v0 v1 v2 v3 v4

private theorem clause4853 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause3486 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4832 P h hp v1 v2 v3 v4 v5

private theorem clause4854 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause3493 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4789 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4855 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause3515 P h hp v0 v1 v2 v3 v4 v5
  · exact clause965 P h hp v0 v1 v2 v3 v4

private theorem clause4856 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4754 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4786 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4857 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4784 P h hp v0 v1 v2 v4 v5
  · exact clause4025 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4858 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4788 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3500 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4859 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4797 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4796 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4860 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4800 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4799 P h hp v0 v1 v2 v4 v5

private theorem clause4861 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4801 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4799 P h hp v0 v1 v2 v4 v5

private theorem clause4862 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4803 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4802 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4863 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4804 P h hp v0 v1 v2 v3 v4 v5
  · exact clause65 P h v1 v2 v3 hp v4 v0

private theorem clause4864 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4810 P h hp v0 v1 v2 v3 v4
  · exact clause3483 P h hp v0 v1 v2 v3 v4

private theorem clause4865 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4814 P h hp v0 v1 v2 v3 v4
  · exact clause963 P h hp v0 v1 v2 v3 v4

private theorem clause4866 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4815 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4822 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4867 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4820 P h hp v0 v2 v3 v4 v5
  · exact clause4819 P h hp v0 v1 v2 v4 v5

private theorem clause4868 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4821 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4817 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4869 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4824 P h hp v0 v1 v2 v3 v4 v5
  · exact clause965 P h hp v0 v1 v2 v3 v4

private theorem clause4870 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4837 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4840 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4871 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4838 P h hp v0 v1 v2 v4 v5
  · exact clause65 P h v1 v2 v3 hp v4 v0

private theorem clause4872 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4838 P h hp v0 v1 v2 v4 v5
  · exact clause4832 P h hp v1 v2 v3 v4 v5

private theorem clause4873 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4839 P h hp v0 v1 v2 v3 v4 v5
  · exact clause4841 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4874 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause4844 P h hp v0 v2 v3 v4 v5
  · exact clause4842 P h hp v0 v1 v2 v3 v4 v5

private theorem clause4875 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4798 P h hp v0 v1 v3 v4
  · exact clause4860 P h hp v0 v1 v2 v3 v4

private theorem clause4876 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4798 P h hp v0 v1 v3 v4
  · exact clause4861 P h hp v0 v1 v2 v3 v4

private theorem clause4877 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4816 P h hp v0 v1 v3 v4
  · exact clause4845 P h hp v0 v1 v2 v3 v4

private theorem clause4878 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4816 P h hp v0 v1 v3 v4
  · exact clause4867 P h hp v0 v1 v2 v3 v4

private theorem clause4879 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4826 P h hp v0 v1 v2 v3 v4
  · exact clause4830 P h hp v0 v1 v2 v3 v4

private theorem clause4880 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4827 P h hp v0 v1 v2 v3 v4
  · exact clause4831 P h hp v0 v1 v2 v3 v4

private theorem clause4881 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4835 P h hp v0 v1 v2 v3 v4
  · exact clause4874 P h hp v0 v1 v2 v3 v4

private theorem clause4882 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4836 P h hp v0 v1 v2 v3 v4
  · exact clause4846 P h hp v0 v1 v2 v3 v4

private theorem clause4883 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4855 P h hp v0 v1 v2 v3 v4
  · exact clause4850 P h hp v0 v1 v2 v3 v4

private theorem clause4884 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4857 P h hp v0 v1 v2 v3 v4
  · exact clause4856 P h hp v0 v1 v2 v3 v4

private theorem clause4885 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4858 P h hp v0 v1 v2 v3 v4
  · exact clause4854 P h hp v0 v1 v2 v3 v4

private theorem clause4886 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4862 P h hp v0 v1 v2 v3 v4
  · exact clause4859 P h hp v0 v1 v2 v3 v4

private theorem clause4887 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4863 P h hp v0 v1 v2 v3 v4
  · exact clause4848 P h hp v0 v1 v2 v3 v4

private theorem clause4888 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4864 P h hp v0 v1 v2 v3
  · exact clause4852 P h hp v0 v1 v2 v3

private theorem clause4889 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4865 P h hp v0 v1 v2 v3
  · exact clause4849 P h hp v0 v1 v2 v3

private theorem clause4890 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4866 P h hp v0 v1 v2 v3 v4
  · exact clause4868 P h hp v0 v1 v2 v3 v4

private theorem clause4891 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4869 P h hp v0 v1 v2 v3 v4
  · exact clause4851 P h hp v0 v1 v2 v3 v4

private theorem clause4892 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4870 P h hp v0 v1 v2 v3 v4
  · exact clause4783 P h hp v0 v1 v3 v4

private theorem clause4893 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4871 P h hp v0 v1 v2 v3 v4
  · exact clause4847 P h hp v0 v1 v2 v3 v4

private theorem clause4894 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4872 P h hp v0 v1 v2 v3 v4
  · exact clause4853 P h hp v0 v1 v2 v3 v4

private theorem clause4895 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause4873 P h hp v0 v1 v2 v3 v4
  · exact clause4783 P h hp v0 v1 v3 v4

private theorem clause4896 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4833 P h v0 v1 v2 v3 hp
  · exact clause4818 P h v0 v1 v3 hp

private theorem clause4897 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4834 P h v0 v1 v2 v3 hp
  · exact clause4818 P h v0 v1 v3 hp

private theorem clause4898 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4892 P h v0 v1 v2 v3 hp
  · exact clause4875 P h v0 v1 v2 v3 hp

private theorem clause4899 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4895 P h v0 v1 v2 v3 hp
  · exact clause4876 P h v0 v1 v2 v3 hp

private theorem clause4900 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4882 P h v0 v1 v2 v3 hp
  · exact clause4877 P h v0 v1 v2 v3 hp

private theorem clause4901 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4881 P h v0 v1 v2 v3 hp
  · exact clause4878 P h v0 v1 v2 v3 hp

private theorem clause4902 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4785 P h v0 v1 v2 v3 hp
  · exact clause4879 P h v0 v1 v2 v3 hp

private theorem clause4903 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4884 P h v0 v1 v2 v3 hp
  · exact clause4880 P h v0 v1 v2 v3 hp

private theorem clause4904 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4894 P h v0 v1 v2 v3 hp
  · exact clause4886 P h v0 v1 v2 v3 hp

private theorem clause4905 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4893 P h v0 v1 v2 v3 hp
  · exact clause4887 P h v0 v1 v2 v3 hp

private theorem clause4906 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4885 P h v0 v1 v2 v3 hp
  · exact clause4890 P h v0 v1 v2 v3 hp

private theorem clause4907 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause4883 P h v0 v1 v2 v3 hp
  · exact clause4891 P h v0 v1 v2 v3 hp

private theorem clause4908 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause4888 P h v0 v1 hp v2
  · exact clause4889 P h v0 v1 hp v2

private theorem clause4909 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause4896 P h v0 v1 hp v2
  · exact clause4897 P h v0 v1 hp v2

private theorem clause4910 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause4899 P h v0 v1 hp v2
  · exact clause4898 P h v0 v1 hp v2

private theorem clause4911 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause4901 P h v0 v1 hp v2
  · exact clause4900 P h v0 v1 hp v2

private theorem clause4912 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause4903 P h v0 v1 hp v2
  · exact clause4902 P h v0 v1 hp v2

private theorem clause4913 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause4905 P h v0 v1 hp v2
  · exact clause4904 P h v0 v1 hp v2

private theorem clause4914 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause4907 P h v0 v1 hp v2
  · exact clause4906 P h v0 v1 hp v2

private theorem clause4915 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause4908 P h hp v0 v1
  · exact clause4806 P h hp v0 v1

private theorem clause4916 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause4911 P h hp v0 v1
  · exact clause4909 P h hp v0 v1

private theorem clause4917 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause4913 P h hp v0 v1
  · exact clause4910 P h hp v0 v1

private theorem clause4918 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause4914 P h hp v0 v1
  · exact clause4912 P h hp v0 v1

private theorem clause4919 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause4917 P h hp v0
  · exact clause4915 P h hp v0

private theorem clause4920 (P : Pattern sevenVertex4) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause4918 P h hp v0
  · exact clause4916 P h hp v0

private theorem clause4921 (P : Pattern sevenVertex4) (h : Satisfies P)  : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause4920 P h hp
  · exact clause4919 P h hp

theorem seven_vertex_case_4 (P : Pattern sevenVertex4) : ¬ Satisfies P := by
  intro h
  exact clause4921 P h

theorem seven_vertex_entry_4 : (instances 7)[4]? =
    some ("theta_1_2_5_rot0", sevenVertex4) := rfl

end Thrackle

#print axioms Thrackle.seven_vertex_case_4
#print axioms Thrackle.seven_vertex_entry_4
