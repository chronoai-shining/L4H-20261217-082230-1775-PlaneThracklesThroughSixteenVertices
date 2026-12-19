import SevenVertexSupport
namespace Thrackle
def sevenVertex2 : Inst := ⟨7, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 4)], [(0, [0, 2, 3]), (4, [4, 5, 7])]⟩
open SevenVertexSupport

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 5 6 = false) (v2 : P.lt 0 4 6 = true) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 6 5 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 0 4 7 = true) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 7 5 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 0 4 7 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 7 6 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 4 6 = true) (v2 : P.lt 1 3 6 = false) : False := by
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 3 4 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 3 7 = false) : False := by
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 3 4 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 4 7 = false) (v2 : P.lt 1 3 7 = true) : False := by
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 7 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) : False := by
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 4 5 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 4 7 = false) : False := by
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 4 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause8 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 5 7 = false) : False := by
  have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 5 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause9 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 5 7 = true) : False := by
  have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 7 6 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause10 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 3 1 7 = true) : False := by
  have rev0 := P.not_lt 3 1 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 6 1 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause11 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 3 5 7 = false) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 5 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause12 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 6 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause13 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause14 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause15 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 4 0 6 = true) : False := by
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 6 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause16 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 1 6 = false) : False := by
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 1 2 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause17 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 5 0 3 = false) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause18 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 5 0 3 = true) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause19 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 6 0 3 = true) : False := by
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause20 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 6 0 4 = true) : False := by
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 4 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause21 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 2 3 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 6 2 4 = true) : False := by
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 4 3 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause22 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause23 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause24 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 7 0 3 = false) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 0 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause25 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 7 0 3 = true) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause26 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 7 1 3 = false) : False := by
  have rev0 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 1 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause27 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 7 = -1) (v2 : P.lt 0 4 7 = false) (v3 : P.sgn 0 5 = -1) : False := by
  have h88 := h.k1 0 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 5 (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause28 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 7 = -1) (v2 : P.lt 0 4 7 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.lt 0 4 5 = false) (v5 : P.lt 0 5 7 = true) : False := by
  have h88 := h.k1 0 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 5 (by decide)
  have rev4 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause29 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 7 = -1) (v2 : P.lt 0 4 7 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.lt 0 4 5 = true) : False := by
  have h88 := h.k1 0 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 5 (by decide)
  have rev4 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause30 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 7 = -1) (v2 : P.lt 0 4 7 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.lt 0 4 5 = true) (v5 : P.lt 0 5 7 = true) : False := by
  have h88 := h.k1 0 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 5 (by decide)
  have rev4 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause31 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  have h89 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h89
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause32 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  have h89 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h89
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause33 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have h91 := k2Parity P 0 2 4 1 2 4 7 <|
    h.k2 0 (by decide) 2 4 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h91
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause34 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have h91 := k2Parity P 0 2 4 1 2 4 7 <|
    h.k2 0 (by decide) 2 4 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h91
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause35 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have h91 := k2Parity P 0 2 4 1 2 4 7 <|
    h.k2 0 (by decide) 2 4 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h91
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause36 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have h92 := k2Parity P 0 2 4 1 2 5 7 <|
    h.k2 0 (by decide) 2 4 1 2 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h92
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause37 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) : False := by
  have h95 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause38 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.lt 0 4 5 = false) : False := by
  have h95 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause39 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.lt 0 4 7 = false) : False := by
  have h96 := k2Parity P 0 3 4 3 4 4 7 <|
    h.k2 0 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause40 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) : False := by
  have h96 := k2Parity P 0 3 4 3 4 4 7 <|
    h.k2 0 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause41 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 6 0 4 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.lt 0 4 7 = true) : False := by
  have h99 := k2Parity P 0 3 6 3 4 6 7 <|
    h.k2 0 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.sgn_anti 0 7 (by decide)
  have rev7 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := h99
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause42 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 6 = -1) (v4 : P.lt 0 4 6 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.lt 0 5 7 = true) : False := by
  have h101 := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have rev4 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have rev6 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have equation := h101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause43 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 0 7 = -1) (v2 : P.lt 0 5 7 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.lt 0 5 6 = true) : False := by
  have h104 := k2Parity P 0 4 5 5 7 5 6 <|
    h.k2 0 (by decide) 4 5 5 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have rev4 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := h104
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause44 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 0 6 = 1) (v2 : P.lt 0 5 6 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.lt 0 5 7 = false) : False := by
  have h106 := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have equation := h106
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause45 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 1 3 = -1) : False := by
  have h107 := h.k1 1 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 3 (by decide)
  have equation := h107
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0] at equation

private theorem clause46 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.sgn 1 7 = 1) (v2 : P.sgn 1 5 = -1) (v3 : P.lt 1 5 7 = false) : False := by
  have h108 := h.k1 1 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 4 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause47 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = 1) : False := by
  have h109 := k2Parity P 1 0 3 0 2 3 4 <|
    h.k2 1 (by decide) 0 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have equation := h109
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause48 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 7 = 1) : False := by
  have h111 := k2Parity P 1 0 4 0 2 4 7 <|
    h.k2 1 (by decide) 0 4 0 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have equation := h111
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause49 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = -1) : False := by
  have h112 := k2Parity P 1 0 4 0 2 5 7 <|
    h.k2 1 (by decide) 0 4 0 2 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 5 (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have equation := h112
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause50 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.lt 1 3 4 = true) (v7 : P.sgn 1 7 = -1) (v8 : P.lt 1 3 7 = true) : False := by
  have h117 := k2Parity P 1 0 4 0 3 4 7 <|
    h.k2 1 (by decide) 0 4 0 3 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 1 4 (by decide)
  have rev6 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 1 7 (by decide)
  have rev8 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := h117
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause51 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 1 4 = -1) (v5 : P.lt 1 3 4 = false) (v6 : P.sgn 1 7 = -1) (v7 : P.lt 1 3 7 = true) : False := by
  have h117 := k2Parity P 1 0 4 0 3 4 7 <|
    h.k2 1 (by decide) 0 4 0 3 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 7 (by decide)
  have rev7 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := h117
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause52 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.lt 1 3 4 = false) (v7 : P.sgn 1 7 = -1) (v8 : P.lt 1 3 7 = false) : False := by
  have h123 := k2Parity P 1 0 4 2 3 4 7 <|
    h.k2 1 (by decide) 0 4 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 1 4 (by decide)
  have rev6 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 1 7 (by decide)
  have rev8 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := h123
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause53 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 1 3 4 = false) (v5 : P.sgn 1 7 = -1) : False := by
  have h128 := k2Parity P 1 3 4 3 4 4 7 <|
    h.k2 1 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have rev4 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have equation := h128
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause54 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 1 3 4 = true) (v5 : P.sgn 1 7 = -1) : False := by
  have h128 := k2Parity P 1 3 4 3 4 4 7 <|
    h.k2 1 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have rev4 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have equation := h128
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause55 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 2 4 7 = false) (v3 : P.sgn 2 5 = -1) : False := by
  have h139 := h.k1 2 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause56 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 2 4 7 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 2 4 5 = false) (v5 : P.lt 2 5 7 = true) : False := by
  have h139 := h.k1 2 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause57 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 2 4 7 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 5 7 = true) : False := by
  have h139 := h.k1 2 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause58 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 2 5 7 = true) : False := by
  have h139 := h.k1 2 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause59 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 2 4 7 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 2 4 5 = false) (v5 : P.lt 2 5 7 = false) : False := by
  have h139 := h.k1 2 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause60 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 2 4 7 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 5 7 = false) : False := by
  have h139 := h.k1 2 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause61 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  have h140 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h140
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause62 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 2 4 = 1) : False := by
  have h140 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h140
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause63 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h141 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h141
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause64 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h142 := k2Parity P 2 1 4 0 1 4 7 <|
    h.k2 2 (by decide) 1 4 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h142
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause65 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h142 := k2Parity P 2 1 4 0 1 4 7 <|
    h.k2 2 (by decide) 1 4 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h142
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause66 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h142 := k2Parity P 2 1 4 0 1 4 7 <|
    h.k2 2 (by decide) 1 4 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h142
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause67 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h142 := k2Parity P 2 1 4 0 1 4 7 <|
    h.k2 2 (by decide) 1 4 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h142
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause68 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h142 := k2Parity P 2 1 4 0 1 4 7 <|
    h.k2 2 (by decide) 1 4 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h142
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause69 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h143 := k2Parity P 2 1 4 0 1 5 7 <|
    h.k2 2 (by decide) 1 4 0 1 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h143
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause70 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h143 := k2Parity P 2 1 4 0 1 5 7 <|
    h.k2 2 (by decide) 1 4 0 1 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h143
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause71 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h143 := k2Parity P 2 1 4 0 1 5 7 <|
    h.k2 2 (by decide) 1 4 0 1 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h143
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause72 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h144 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause73 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h144 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause74 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h144 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause75 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h145 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h145
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause76 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h145 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h145
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause77 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h145 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h145
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause78 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h145 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h145
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause79 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) : False := by
  have h146 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have equation := h146
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause80 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) : False := by
  have h146 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have equation := h146
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause81 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 2 4 5 = false) : False := by
  have h146 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have equation := h146
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause82 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 4 7 = true) : False := by
  have h147 := k2Parity P 2 3 4 3 4 4 7 <|
    h.k2 2 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause83 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) : False := by
  have h147 := k2Parity P 2 3 4 3 4 4 7 <|
    h.k2 2 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause84 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 4 7 = false) : False := by
  have h147 := k2Parity P 2 3 4 3 4 4 7 <|
    h.k2 2 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause85 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 4 7 = false) : False := by
  have h147 := k2Parity P 2 3 4 3 4 4 7 <|
    h.k2 2 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause86 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.lt 2 4 7 = false) : False := by
  have h150 := k2Parity P 2 3 6 3 4 6 7 <|
    h.k2 2 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.sgn_anti 2 7 (by decide)
  have rev7 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h150
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause87 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h150 := k2Parity P 2 3 6 3 4 6 7 <|
    h.k2 2 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h150
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause88 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 2 6 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 2 4 5 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.lt 2 4 6 = false) : False := by
  have h151 := k2Parity P 2 4 5 4 5 5 6 <|
    h.k2 2 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have equation := h151
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause89 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 2 6 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 2 4 5 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 2 5 6 = false) : False := by
  have h151 := k2Parity P 2 4 5 4 5 5 6 <|
    h.k2 2 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have equation := h151
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause90 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 2 4 6 = false) (v6 : P.sgn 2 7 = -1) (v7 : P.lt 2 4 7 = true) : False := by
  have h152 := k2Parity P 2 4 6 4 5 6 7 <|
    h.k2 2 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 7 (by decide)
  have rev7 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h152
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause91 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.lt 2 5 6 = false) (v6 : P.sgn 2 7 = 1) (v7 : P.lt 2 5 7 = false) : False := by
  have h152 := k2Parity P 2 4 6 4 5 6 7 <|
    h.k2 2 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 7 (by decide)
  have rev7 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h152
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause92 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 5 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 2 5 7 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.lt 2 6 7 = true) : False := by
  have h155 := k2Parity P 2 4 5 5 7 5 6 <|
    h.k2 2 (by decide) 4 5 5 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 5 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h155
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause93 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 5 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 2 5 7 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.lt 2 5 6 = false) : False := by
  have h155 := k2Parity P 2 4 5 5 7 5 6 <|
    h.k2 2 (by decide) 4 5 5 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 5 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have equation := h155
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause94 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 5 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 6 = 1) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 5 7 = true) : False := by
  have h156 := k2Parity P 2 4 6 5 7 6 7 <|
    h.k2 2 (by decide) 4 6 5 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 5 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h156
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

private theorem clause95 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) (v1 : P.sgn 3 5 = -1) : False := by
  have h158 := h.k1 3 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 7 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1] at equation

private theorem clause96 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 3 5 7 = true) : False := by
  have h158 := h.k1 3 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 7 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause97 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 3 7 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 3 5 7 = false) : False := by
  have h158 := h.k1 3 (by decide) 4 4 5 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 7 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause98 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  have h166 := k2Parity P 3 2 4 1 2 4 7 <|
    h.k2 3 (by decide) 2 4 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h166
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause99 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 6 = true) (v1 : P.lt 6 1 3 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 7 1 3 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.lt 3 1 6 = true) (v9 : P.sgn 3 7 = 1) (v10 : P.lt 3 1 7 = true) : False := by
  have h169 := k2Parity P 3 2 6 1 2 6 7 <|
    h.k2 3 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 3 (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 1 6 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 3 7 (by decide)
  have rev10 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := h169
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9, ← rev10, v10] at equation

private theorem clause100 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  have h173 := k2Parity P 3 4 6 4 7 6 7 <|
    h.k2 3 (by decide) 4 6 4 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h173
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause101 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = -1) : False := by
  have h177 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have equation := h177
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1] at equation

private theorem clause102 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 0 2 = true) : False := by
  have h177 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h177
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause103 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 4 0 2 = false) : False := by
  have h177 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h177
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause104 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.lt 4 0 2 = false) (v8 : P.sgn 4 6 = 1) (v9 : P.lt 4 0 6 = false) (v10 : P.lt 4 2 6 = true) : False := by
  have h180 := k2Parity P 4 0 5 0 2 5 6 <|
    h.k2 4 (by decide) 0 5 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 4 (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 4 6 (by decide)
  have rev9 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev10 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := h180
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9, ← rev10, v10] at equation

private theorem clause105 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 6 0 4 = false) (v2 : P.lt 0 4 7 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 2 4 7 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.lt 4 0 2 = false) (v9 : P.sgn 4 6 = 1) : False := by
  have h181 := k2Parity P 4 0 6 0 2 6 7 <|
    h.k2 4 (by decide) 0 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 4 (by decide)
  have rev7 := P.sgn_anti 2 4 (by decide)
  have rev8 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 4 6 (by decide)
  have equation := h181
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9] at equation

private theorem clause106 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 4 = -1) : False := by
  have h186 := k2Parity P 4 0 1 2 3 0 1 <|
    h.k2 4 (by decide) 0 1 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have equation := h186
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause107 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 4 6 = 1) (v5 : P.lt 4 2 6 = true) : False := by
  have h188 := k2Parity P 4 0 5 2 3 5 6 <|
    h.k2 4 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := h188
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause108 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  have h189 := k2Parity P 4 0 6 2 3 6 7 <|
    h.k2 4 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have equation := h189
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause109 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 4 6 = false) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.lt 4 1 2 = true) (v8 : P.sgn 4 6 = 1) (v9 : P.lt 4 1 6 = true) (v10 : P.lt 4 2 6 = true) : False := by
  have h194 := k2Parity P 4 2 6 1 2 6 7 <|
    h.k2 4 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 4 (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 4 6 (by decide)
  have rev9 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have rev10 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := h194
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9, ← rev10, v10] at equation

private theorem clause110 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 4 6 = true) (v1 : P.lt 6 1 4 = true) (v2 : P.lt 1 4 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.lt 4 1 2 = true) (v9 : P.sgn 4 6 = 1) (v10 : P.lt 4 1 6 = true) (v11 : P.lt 4 2 6 = true) : False := by
  have h194 := k2Parity P 4 2 6 1 2 6 7 <|
    h.k2 4 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 4 (by decide)
  have rev7 := P.sgn_anti 2 4 (by decide)
  have rev8 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 4 6 (by decide)
  have rev10 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have rev11 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := h194
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9, ← rev10, v10, ← rev11, v11] at equation

private theorem clause111 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 4 6 = -1) : False := by
  have h195 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 4 6 (by decide)
  have equation := h195
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0] at equation

private theorem clause112 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 5 0 2 = true) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause113 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = true) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause114 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 0 2 = true) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause115 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause116 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause117 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = 1) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause118 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 1 5 = 1) (v3 : P.lt 5 1 2 = true) (v4 : P.lt 5 0 2 = true) : False := by
  have h198 := k2Parity P 5 0 2 0 2 1 2 <|
    h.k2 5 (by decide) 0 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h198
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

private theorem clause119 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.lt 5 0 3 = true) : False := by
  have h199 := k2Parity P 5 0 3 0 2 3 4 <|
    h.k2 5 (by decide) 0 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := h199
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause120 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h200 := k2Parity P 5 0 6 0 2 6 7 <|
    h.k2 5 (by decide) 0 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h200
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause121 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.lt 5 0 2 = true) : False := by
  have h200 := k2Parity P 5 0 6 0 2 6 7 <|
    h.k2 5 (by decide) 0 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have rev6 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h200
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause122 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 0 3 = false) : False := by
  have h203 := k2Parity P 5 0 3 0 3 3 4 <|
    h.k2 5 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := h203
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause123 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 0 3 = true) : False := by
  have h203 := k2Parity P 5 0 3 0 3 3 4 <|
    h.k2 5 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := h203
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause124 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
  have h207 := k2Parity P 5 0 3 2 3 3 4 <|
    h.k2 5 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h207
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause125 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 2 3 = true) : False := by
  have h207 := k2Parity P 5 0 3 2 3 3 4 <|
    h.k2 5 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h207
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause126 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 2 3 = true) : False := by
  have h207 := k2Parity P 5 0 3 2 3 3 4 <|
    h.k2 5 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h207
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause127 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.lt 5 2 3 = false) : False := by
  have h208 := k2Parity P 5 0 6 2 3 6 7 <|
    h.k2 5 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause128 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.lt 5 2 3 = true) : False := by
  have h208 := k2Parity P 5 0 6 2 3 6 7 <|
    h.k2 5 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause129 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 5 2 3 = true) : False := by
  have h208 := k2Parity P 5 0 6 2 3 6 7 <|
    h.k2 5 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause130 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  have h208 := k2Parity P 5 0 6 2 3 6 7 <|
    h.k2 5 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause131 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 1 5 7 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 1 5 = 1) : False := by
  have h211 := k2Parity P 5 1 6 0 1 6 7 <|
    h.k2 5 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 1 5 (by decide)
  have equation := h211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause132 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 5 6 = true) (v1 : P.lt 1 5 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.lt 5 1 2 = false) : False := by
  have h213 := k2Parity P 5 2 6 1 2 6 7 <|
    h.k2 5 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 5 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have rev6 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have equation := h213
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause133 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.sgn 3 5 = 1) : False := by
  have h214 := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have equation := h214
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause134 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.sgn 3 5 = 1) : False := by
  have h214 := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have equation := h214
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause135 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 6 = -1) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 2 6 = -1) : False := by
  have h215 := h.k1 6 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have equation := h215
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause136 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 2 6 = -1) (v3 : P.lt 6 0 2 = false) : False := by
  have h215 := h.k1 6 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h215
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause137 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 4 6 = 1) (v8 : P.lt 6 0 4 = false) : False := by
  have h219 := k2Parity P 6 0 3 0 2 3 4 <|
    h.k2 6 (by decide) 0 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have rev8 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := h219
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause138 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 4 6 = 1) (v8 : P.lt 6 0 4 = false) : False := by
  have h221 := k2Parity P 6 0 4 0 2 4 7 <|
    h.k2 6 (by decide) 0 4 0 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have rev8 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := h221
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause139 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 6 = true) (v1 : P.lt 1 3 6 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 1 6 = 1) : False := by
  have h223 := k2Parity P 6 0 1 0 3 0 1 <|
    h.k2 6 (by decide) 0 1 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h223
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause140 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 4 6 = 1) (v6 : P.lt 6 2 4 = false) : False := by
  have h231 := k2Parity P 6 0 3 2 3 3 4 <|
    h.k2 6 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := h231
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause141 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 4 6 = 1) (v8 : P.lt 6 2 4 = false) (v9 : P.lt 6 3 4 = false) : False := by
  have h232 := k2Parity P 6 0 4 2 3 4 5 <|
    h.k2 6 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have rev8 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev9 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h232
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8, ← rev9, v9] at equation

private theorem clause142 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 4 6 = 1) (v8 : P.lt 6 2 4 = false) : False := by
  have h232 := k2Parity P 6 0 4 2 3 4 5 <|
    h.k2 6 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have rev8 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := h232
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause143 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  have h234 := k2Parity P 6 0 4 2 3 5 7 <|
    h.k2 6 (by decide) 0 4 2 3 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have equation := h234
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause144 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 6 = true) (v1 : P.lt 1 4 6 = true) (v2 : P.lt 2 4 6 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 6 1 3 = true) (v7 : P.sgn 4 6 = 1) (v8 : P.lt 6 1 4 = false) : False := by
  have h240 := k2Parity P 6 2 3 1 2 3 4 <|
    h.k2 6 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 6 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have rev8 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have equation := h240
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause145 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = 1) : False := by
  have h246 := k2Parity P 6 3 4 3 4 5 7 <|
    h.k2 6 (by decide) 3 4 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.sgn_anti 4 6 (by decide)
  have equation := h246
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause146 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = -1) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause147 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause148 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause149 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause150 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause151 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 7 0 2 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause152 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 7 0 2 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause153 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause154 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause155 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause156 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 7 0 1 = false) : False := by
  have h248 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have equation := h248
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause157 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 7 1 2 = true) : False := by
  have h248 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h248
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause158 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 3 7 = -1) : False := by
  have h250 := k2Parity P 7 0 3 0 2 3 4 <|
    h.k2 7 (by decide) 0 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h250
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause159 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.lt 7 0 2 = false) : False := by
  have h251 := k2Parity P 7 0 5 0 2 5 6 <|
    h.k2 7 (by decide) 0 5 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have rev6 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h251
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause160 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h251 := k2Parity P 7 0 5 0 2 5 6 <|
    h.k2 7 (by decide) 0 5 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h251
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause161 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.lt 7 0 2 = false) : False := by
  have h251 := k2Parity P 7 0 5 0 2 5 6 <|
    h.k2 7 (by decide) 0 5 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have rev6 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h251
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause162 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.lt 7 0 1 = false) : False := by
  have h252 := k2Parity P 7 0 1 0 3 0 1 <|
    h.k2 7 (by decide) 0 1 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause163 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 0 3 = false) : False := by
  have h254 := k2Parity P 7 0 3 0 3 3 4 <|
    h.k2 7 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := h254
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause164 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 0 7 = -1) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.lt 7 1 2 = true) : False := by
  have h256 := k2Parity P 7 0 1 2 3 0 1 <|
    h.k2 7 (by decide) 0 1 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h256
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause165 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
  have h258 := k2Parity P 7 0 3 2 3 3 4 <|
    h.k2 7 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h258
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause166 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
  have h258 := k2Parity P 7 0 3 2 3 3 4 <|
    h.k2 7 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h258
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause167 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = false) : False := by
  have h258 := k2Parity P 7 0 3 2 3 3 4 <|
    h.k2 7 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h258
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause168 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  have h259 := k2Parity P 7 0 5 2 3 5 6 <|
    h.k2 7 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h259
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause169 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 7 2 3 = false) : False := by
  have h259 := k2Parity P 7 0 5 2 3 5 6 <|
    h.k2 7 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h259
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause170 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 7 2 3 = true) : False := by
  have h259 := k2Parity P 7 0 5 2 3 5 6 <|
    h.k2 7 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h259
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause171 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 1 4 7 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.lt 7 0 3 = true) : False := by
  have h261 := k2Parity P 7 1 3 0 1 3 4 <|
    h.k2 7 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := h261
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause172 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 1 4 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 7 1 3 = false) : False := by
  have h261 := k2Parity P 7 1 3 0 1 3 4 <|
    h.k2 7 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have equation := h261
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause173 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 7 = false) (v3 : P.lt 1 6 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = -1) : False := by
  have h262 := k2Parity P 7 1 5 0 1 5 6 <|
    h.k2 7 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have equation := h262
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause174 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 7 = true) (v3 : P.lt 1 6 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = 1) (v6 : P.lt 7 0 1 = false) : False := by
  have h262 := k2Parity P 7 1 5 0 1 5 6 <|
    h.k2 7 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have equation := h262
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause175 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 1 4 7 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 7 2 3 = true) : False := by
  have h263 := k2Parity P 7 2 3 1 2 3 4 <|
    h.k2 7 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h263
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause176 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 5 7 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.lt 7 1 2 = true) : False := by
  have h264 := k2Parity P 7 2 5 1 2 5 6 <|
    h.k2 7 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have rev6 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h264
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause177 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 5 7 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 1 7 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.lt 7 1 2 = false) : False := by
  have h264 := k2Parity P 7 2 5 1 2 5 6 <|
    h.k2 7 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have rev6 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h264
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause178 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 7 = 1) : False := by
  have h265 := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause179 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.sgn 3 7 = 1) : False := by
  have h265 := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex2,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause180 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 1 5 7 = true) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 5 7 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause131 P h v0 v1 hp v2 v6 v7
  · exact clause132 P h hp v2 v3 v4 v7 v8 v5

private theorem clause181 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 1 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause36 P h hp v2 v1 v4 v6 v5
  · exact clause49 P h hp v2 v0 v3 v8 v7

private theorem clause182 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 4 6 = true) (v1 : P.lt 1 3 6 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 3 1 6 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 6 1 4 = false) (v7 : P.lt 6 2 3 = true) (v8 : P.lt 7 1 3 = false) (v9 : P.lt 7 2 3 = false) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 1 6 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 6 = -1) (v15 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause99 P h v1 hp v2 v8 v7 v9 v10 v14 v4 v13 v5
  · exact clause144 P h v1 v0 v3 v11 v12 v14 hp v15 v6

private theorem clause183 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 4 6 = true) (v1 : P.lt 1 3 6 = true) (v2 : P.lt 1 4 7 = true) (v3 : P.lt 1 3 7 = true) (v4 : P.lt 2 4 6 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 1 6 = true) (v7 : P.lt 3 1 7 = true) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 1 6 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 6 2 4 = false) (v13 : P.lt 7 1 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 1 3 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 1 6 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 6 = -1) (v22 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 1 4
  · exact clause182 P h v0 v1 v3 v4 v6 v7 hp v11 v13 v14 v15 v17 v19 v20 v21 v22
  · exact clause110 P h v0 hp v2 v4 v12 v5 v16 v18 v8 v22 v9 v10

private theorem clause184 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 4 6 = true) (v1 : P.lt 1 3 6 = true) (v2 : P.lt 1 4 7 = true) (v3 : P.lt 1 3 7 = true) (v4 : P.lt 2 4 6 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 1 6 = true) (v7 : P.lt 3 1 7 = true) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 1 6 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 6 0 3 = true) (v12 : P.lt 6 2 3 = true) (v13 : P.lt 6 2 4 = false) (v14 : P.lt 7 1 3 = false) (v15 : P.lt 7 2 3 = false) (v16 : P.sgn 0 6 = -1) (v17 : P.sgn 1 3 = 1) (v18 : P.sgn 1 4 = -1) (v19 : P.sgn 2 4 = 1) (v20 : P.sgn 2 6 = -1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 6 = -1) (v23 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause139 P h v6 v1 v16 v22 v11 hp
  · exact clause183 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15 v17 v18 hp v19 v20 v21 v22 v23

private theorem clause185 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 4 6 = true) (v2 : P.lt 1 4 7 = true) (v3 : P.lt 1 3 7 = true) (v4 : P.lt 2 4 6 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 1 6 = true) (v7 : P.lt 3 1 7 = true) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 1 6 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 6 0 3 = true) (v12 : P.lt 6 2 3 = true) (v13 : P.lt 6 2 4 = false) (v14 : P.lt 7 1 3 = false) (v15 : P.lt 7 2 3 = false) (v16 : P.sgn 0 6 = -1) (v17 : P.sgn 1 3 = 1) (v18 : P.sgn 1 4 = -1) (v19 : P.sgn 2 4 = 1) (v20 : P.sgn 2 6 = -1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 6 = -1) (v23 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 1 3 6
  · exact clause3 P h v0 v1 hp
  · exact clause184 P h v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23

private theorem clause186 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 1 6 = true) (v6 : P.lt 3 1 7 = true) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 1 6 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 6 0 3 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 6 2 4 = false) (v13 : P.lt 7 1 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 1 3 = 1) (v17 : P.sgn 1 4 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 6 = -1) (v22 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 1 4 6
  · exact clause109 P h hp v1 v3 v12 v4 v17 v18 v7 v22 v8 v9
  · exact clause185 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause187 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 1 6 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 6 0 3 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 6 2 4 = false) (v13 : P.lt 7 1 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 1 3 = 1) (v17 : P.sgn 1 4 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 6 = -1) (v22 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 1 6
  · exact clause10 P h hp v6 v5
  · exact clause186 P h v0 v1 v2 v3 v4 hp v5 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause188 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 6 0 3 = true) (v10 : P.lt 6 2 3 = true) (v11 : P.lt 6 2 4 = false) (v12 : P.lt 7 1 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 6 = -1) (v15 : P.sgn 1 3 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 6 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 6 = -1) (v21 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 1 6
  · exact clause16 P h v7 v8 hp
  · exact clause187 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause189 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 7 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause173 P h v0 v1 v2 hp v6 v7
  · exact clause176 P h v2 hp v3 v4 v7 v8 v5

private theorem clause190 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 7 = true) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.lt 7 1 2 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause174 P h v0 v1 v2 hp v7 v8 v5
  · exact clause177 P h v2 hp v3 v4 v8 v9 v6

private theorem clause191 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 1 5 = -1) (v10 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause46 P h v7 v8 v9 hp
  · exact clause190 P h v0 v1 hp v2 v3 v4 v5 v6 v8 v10

private theorem clause192 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 5 7 = true) (v5 : P.lt 2 6 7 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause189 P h v1 v2 hp v4 v5 v7 v8 v10 v12
  · exact clause180 P h v0 v1 hp v3 v4 v6 v9 v11 v13

private theorem clause193 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 5 7 = true) (v5 : P.lt 2 6 7 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 2 = true) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = false) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 1 7 = -1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause192 P h v0 v1 v2 v3 v4 v5 v6 v9 v11 v12 v13 hp v14 v15
  · exact clause181 P h v6 v7 v8 v9 v10 v11 v12 v13 hp

private theorem clause194 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 5 1 2 = true) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 7 0 1 = false) (v7 : P.lt 7 1 2 = false) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 1 7 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause118 P h v9 v13 hp v4 v5
  · exact clause191 P h v0 v1 v2 v3 v6 v7 v8 v10 v11 hp v12

private theorem clause195 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.lt 6 0 4 = true) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause20 P h v0 hp v1
  · exact clause100 P h hp v2 v3

private theorem clause196 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 6 2 3 = false) (v1 : P.lt 6 2 4 = true) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause21 P h v0 hp v1
  · exact clause100 P h hp v2 v3

private theorem clause197 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause107 P h v0 v1 hp v3 v6 v2
  · exact clause100 P h hp v4 v5

private theorem clause198 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause108 P h v0 v2 v1 hp v3 v6
  · exact clause100 P h hp v4 v5

private theorem clause199 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause141 P h v1 v3 v0 v2 v6 v8 v4 v9 v5 hp
  · exact clause100 P h hp v7 v8

private theorem clause201 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.lt 6 2 4 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 6 = -1) (v11 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause105 P h v0 hp v1 v2 v6 v3 v7 v8 v4 v11
  · exact clause195 P h v5 hp v9 v10

private theorem clause202 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause137 P h v0 v2 v1 v4 v5 v7 v3 v8 hp
  · exact clause195 P h v3 hp v6 v7

private theorem clause203 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 4 0 6 = false) (v6 : P.lt 6 0 3 = true) (v7 : P.lt 7 0 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 6 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause138 P h v0 v5 v2 v3 v4 v10 v11 v12 hp
  · exact clause41 P h v6 v7 v5 hp v8 v10 v9 v1

private theorem clause204 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 5 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause42 P h hp v4 v6 v7 v0 v5 v1
  · exact clause15 P h v2 v3 hp

private theorem clause205 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.lt 6 2 4 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 6 = -1) (v14 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause104 P h v0 v1 v2 v3 v7 v8 v10 v4 v14 hp v5
  · exact clause202 P h v1 v3 hp v6 v9 v11 v12 v13 v14

private theorem clause207 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 4 2 6 = false) (v7 : P.lt 6 0 3 = true) (v8 : P.lt 7 0 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 6 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause203 P h v0 v1 v2 v3 v4 hp v7 v8 v9 v10 v11 v12 v13
  · exact clause15 P h v5 v6 hp

private theorem clause208 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 1 4 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause47 P h v0 v1 hp v2
  · exact clause45 P h hp

private theorem clause209 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 3 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause50 P h v3 v4 v2 v5 hp v6 v0 v7 v1
  · exact clause45 P h hp

private theorem clause210 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause51 P h v3 v4 v2 hp v5 v0 v6 v1
  · exact clause45 P h hp

private theorem clause211 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause52 P h v3 v4 v2 v5 hp v6 v0 v7 v1
  · exact clause45 P h hp

private theorem clause212 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause53 P h v1 v2 hp v3 v0 v4
  · exact clause45 P h hp

private theorem clause213 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause54 P h v1 v2 hp v3 v0 v4
  · exact clause45 P h hp

private theorem clause214 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause98 P h v0 v1 v2 v3 hp v4
  · exact clause45 P h hp

private theorem clause215 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 6 0 3 = true) (v10 : P.lt 6 2 3 = true) (v11 : P.lt 6 2 4 = false) (v12 : P.lt 7 1 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 6 = -1) (v15 : P.sgn 1 4 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 6 = -1) (v20 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause188 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v15 v16 v17 v18 v19 v20
  · exact clause45 P h hp

private theorem clause216 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 0 5 7 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause0 P h v0 hp v1
  · exact clause43 P h v4 v3 v2 v5 hp

private theorem clause219 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause120 P h hp v0 v1 v2 v4 v6
  · exact clause44 P h v4 v5 hp v3 v0

private theorem clause221 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 1 7 = -1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause121 P h hp v0 v2 v3 v11 v14 v6
  · exact clause193 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause222 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 1 3 4 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause5 P h v1 hp v2
  · exact clause171 P h v0 v2 v3 hp v5 v6 v7 v4

private theorem clause223 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 6 0 3 = true) (v10 : P.lt 6 2 3 = true) (v11 : P.lt 6 2 4 = false) (v12 : P.lt 7 1 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 1 7 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 6 = -1) (v22 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause172 P h v0 v2 v5 hp v14 v17 v20 v12
  · exact clause215 P h v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15 v16 v18 v19 v20 v21 v22

private theorem clause224 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause175 P h v1 v3 hp v2 v5 v6 v7 v4
  · exact clause4 P h v0 hp v1

private theorem clause225 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v0 v1 hp
  · exact clause48 P h v0 v2 v1 v3 hp v4

private theorem clause226 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v1 v2 hp
  · exact clause106 P h v0 v4 v3 hp

private theorem clause227 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 5 1 2 = true) (v7 : P.lt 5 0 2 = true) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = false) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 1 7 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v4 v5 hp
  · exact clause194 P h v0 v1 v2 v3 v6 v7 v8 v9 v10 v11 hp v12 v13 v14

private theorem clause228 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.lt 7 1 3 = true) (v7 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v3 v4 hp
  · exact clause209 P h v0 v1 v2 v3 v5 v6 hp v7

private theorem clause229 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v3 v4 hp
  · exact clause210 P h v0 v1 v2 v3 v5 hp v6

private theorem clause230 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 1 3 = true) (v7 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v3 v4 hp
  · exact clause211 P h v0 v1 v2 v4 v5 v6 hp v7

private theorem clause231 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 3 = true) (v5 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v2 v3 hp
  · exact clause212 P h v0 v1 v4 hp v5

private theorem clause232 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 3 = true) (v5 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v2 v3 hp
  · exact clause213 P h v0 v1 v4 hp v5

private theorem clause233 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 6 0 3 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 6 2 4 = false) (v13 : P.lt 7 1 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 6 = -1) (v17 : P.sgn 1 7 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 6 = -1) (v22 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause208 P h v7 v8 hp
  · exact clause223 P h v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v14 v15 v16 hp v17 v18 v19 v20 v21 v22

private theorem clause234 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause26 P h v2 v3 hp
  · exact clause214 P h v0 v1 hp v3 v4

private theorem clause235 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 2 3 = true) (v8 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause26 P h v6 v7 hp
  · exact clause228 P h v0 v1 v2 v3 v4 v5 hp v8

private theorem clause236 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause26 P h v5 v6 hp
  · exact clause230 P h v0 v1 v2 v3 v4 v5 hp v7

private theorem clause237 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause26 P h v4 v5 hp
  · exact clause231 P h v0 v1 v2 v3 hp v6

private theorem clause238 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause26 P h v4 v5 hp
  · exact clause232 P h v0 v1 v2 v3 hp v6

private theorem clause239 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 6 0 3 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 6 2 4 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 1 7 = -1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 6 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 6 = -1) (v21 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause233 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v16 v17 v18 v19 v20 v21
  · exact clause232 P h v1 v5 v7 v8 hp v16

private theorem clause240 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 3 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause140 P h v0 v1 v4 v5 v2 hp v3
  · exact clause111 P h hp

private theorem clause241 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause142 P h v1 v3 v0 v2 v6 v7 v4 hp v5
  · exact clause111 P h hp

private theorem clause242 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause145 P h v0 v1 v2 hp
  · exact clause111 P h hp

private theorem clause243 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause197 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause111 P h hp

private theorem clause244 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause198 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause111 P h hp

private theorem clause245 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause199 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause111 P h hp

private theorem clause246 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.lt 6 2 4 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause201 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause111 P h hp

private theorem clause247 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.lt 6 2 4 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause205 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause111 P h hp

private theorem clause249 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 4 2 6 = false) (v7 : P.lt 6 0 3 = true) (v8 : P.lt 7 0 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 6 = -1) (v12 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause207 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause111 P h hp

private theorem clause250 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 6 0 3 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 6 2 4 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 1 7 = -1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 6 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause239 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 hp
  · exact clause111 P h hp

private theorem clause251 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 0 4 7 = true) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause2 P h v0 hp v2
  · exact clause159 P h v1 hp v3 v4 v6 v7 v5

private theorem clause254 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 7 0 1 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause221 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause161 P h v0 hp v2 v3 v9 v12 v8

private theorem clause255 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 1 2 = true) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = false) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 1 7 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause227 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause160 P h v0 hp v1 v2 v9 v12

private theorem clause256 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 0 4 7 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = false) (v8 : P.lt 6 0 3 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 0 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 0 6 = -1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause249 P h v0 v2 hp v3 v5 v6 v7 v8 v10 v11 v12 v13 v15
  · exact clause159 P h v1 hp v4 v5 v12 v14 v9

private theorem clause257 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause72 P h v1 v2 v0 hp v6 v7
  · exact clause75 P h v2 v4 hp v3 v7 v5

private theorem clause258 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause73 P h v1 v2 v0 hp v6 v7
  · exact clause77 P h v2 v4 hp v3 v7 v5

private theorem clause259 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause76 P h v2 v4 hp v3 v7 v5
  · exact clause74 P h v1 v2 v0 hp v6 v7

private theorem clause260 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause78 P h v2 v4 hp v3 v7 v5
  · exact clause74 P h v1 v2 v0 hp v6 v7

private theorem clause262 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause19 P h hp v3 v2
  · exact clause259 P h v0 v1 hp v4 v5 v6 v7 v8

private theorem clause264 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause136 P h v4 v8 v7 hp
  · exact clause258 P h v0 v1 hp v2 v3 v5 v6 v7

private theorem clause265 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause257 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause260 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause266 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v0 v1 hp
  · exact clause135 P h v3 hp v2 v4

private theorem clause267 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v2 v3 hp
  · exact clause143 P h v0 v1 v2 v3 v4 hp

private theorem clause268 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v0 v1 hp
  · exact clause196 P h v2 v3 v4 hp

private theorem clause269 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v1 v2 hp
  · exact clause240 P h v0 v3 v4 v5 v6 hp

private theorem clause270 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.lt 6 2 4 = false) (v7 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v2 v3 hp
  · exact clause241 P h v0 v1 v2 v4 v5 v6 v7 hp

private theorem clause271 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v2 v3 hp
  · exact clause243 P h v0 v1 v4 v5 v6 hp

private theorem clause272 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v2 v3 hp
  · exact clause244 P h v0 v1 v4 v5 v6 hp

private theorem clause273 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.lt 6 2 4 = false) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v2 v3 hp
  · exact clause245 P h v0 v1 v2 v4 v5 v6 v7 v8 hp

private theorem clause274 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 6 0 3 = false) (v8 : P.lt 6 2 4 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v4 v5 hp
  · exact clause246 P h v0 v1 v2 v3 v6 v7 v8 v9 v10 v11 hp

private theorem clause275 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 6 0 3 = false) (v9 : P.lt 6 2 4 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 6 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v4 v5 hp
  · exact clause247 P h v0 v1 v2 v3 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp

private theorem clause276 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 1 7 = true) (v7 : P.lt 3 6 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 6 0 3 = true) (v12 : P.lt 6 2 3 = true) (v13 : P.lt 6 2 4 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 6 = -1) (v17 : P.sgn 1 7 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v5 v7 hp
  · exact clause250 P h v0 v1 v2 v3 v4 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 hp

private theorem clause277 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause242 P h v0 v1 hp
  · exact clause264 P h v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause278 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause162 P h v1 hp v6 v8 v5 v7 v4
  · exact clause229 P h v0 hp v1 v2 v3 v4 v7

private theorem clause280 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 6 0 3 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 6 2 4 = false) (v13 : P.lt 7 0 1 = false) (v14 : P.lt 7 0 3 = false) (v15 : P.lt 7 2 3 = false) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 0 6 = -1) (v18 : P.sgn 1 7 = -1) (v19 : P.sgn 2 4 = 1) (v20 : P.sgn 2 6 = -1) (v21 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause162 P h v5 hp v16 v21 v14 v18 v13
  · exact clause276 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v15 v16 v17 v18 v19 v20 v21

private theorem clause281 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 2 3 = true) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause224 P h v0 hp v1 v2 v7 v8 v9 v10
  · exact clause235 P h v0 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause282 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 1 3 4 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 3 = true) (v7 : P.lt 7 2 3 = true) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause236 P h v1 hp v2 v3 v4 v5 v7 v9
  · exact clause222 P h v0 v1 hp v2 v6 v8 v9 v10

private theorem clause283 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause236 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause234 P h v0 hp v4 v5 v7

private theorem clause285 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 0 4 7 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 3 6 7 = false) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 4 2 6 = false) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 0 3 = false) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 6 = -1) (v15 : P.sgn 2 7 = 1) (v16 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause266 P h v6 v7 hp v14 v16
  · exact clause256 P h v0 v1 v2 v3 v4 v5 v8 v9 hp v10 v11 v12 v13 v14 v15 v16

private theorem clause287 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 6 2 3 = true) (v11 : P.lt 6 2 4 = false) (v12 : P.lt 7 0 1 = false) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 6 = -1) (v17 : P.sgn 1 7 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause266 P h v4 v6 hp v16 v19
  · exact clause280 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause290 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 6 2 3 = false) (v10 : P.lt 6 2 4 = false) (v11 : P.lt 7 1 2 = false) (v12 : P.lt 7 0 2 = false) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause274 P h v0 v1 v2 v3 v4 v5 v6 hp v10 v13 v14 v18
  · exact clause262 P h v7 v8 hp v9 v11 v12 v15 v16 v17

private theorem clause291 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 6 2 3 = false) (v11 : P.lt 6 2 4 = false) (v12 : P.lt 7 1 2 = false) (v13 : P.lt 7 0 2 = false) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 6 = 1) (v20 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause275 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v11 v14 v15 v16 v19 v20
  · exact clause262 P h v8 v9 hp v10 v12 v13 v17 v18 v19

private theorem clause293 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause237 P h hp v0 v1 v2 v3 v4 v5
  · exact clause238 P h hp v0 v1 v2 v3 v4 v5

private theorem clause294 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause278 P h hp v0 v1 v2 v3 v4 v6 v7 v9
  · exact clause226 P h hp v1 v2 v5 v8

private theorem clause295 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 1 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 1 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.lt 6 2 4 = false) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 1 7 = -1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 6 = -1) (v19 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause278 P h hp v4 v6 v7 v11 v12 v14 v16 v19
  · exact clause287 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19

private theorem clause296 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause282 P h v0 hp v1 v2 v3 v4 v5 v6 v8 v9 v11
  · exact clause226 P h hp v2 v3 v7 v10

private theorem clause297 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause283 P h hp v0 v1 v2 v3 v4 v6 v8
  · exact clause226 P h hp v1 v2 v5 v7

private theorem clause298 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause283 P h hp v1 v2 v3 v5 v6 v7 v9
  · exact clause281 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause299 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause164 P h hp v7 v8 v5 v3 v6 v2
  · exact clause293 P h hp v0 v1 v2 v4 v6

private theorem clause300 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause164 P h hp v9 v10 v6 v4 v7 v3
  · exact clause294 P h hp v0 v1 v2 v4 v5 v6 v7 v8 v10

private theorem clause301 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 0 1 = false) (v6 : P.lt 4 1 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.lt 6 2 4 = false) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 1 7 = -1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause164 P h hp v18 v20 v14 v12 v16 v11
  · exact clause295 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15 v16 v17 v19 v20

private theorem clause302 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause296 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause293 P h hp v1 v2 v3 v5 v8

private theorem clause303 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause297 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause293 P h hp v0 v1 v2 v3 v5

private theorem clause304 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause298 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause293 P h hp v1 v2 v4 v5 v6

private theorem clause305 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v0 v1 v2 v3 hp
  · exact clause156 P h v5 v6 v4 hp v2

private theorem clause306 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 1 2 = true) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = false) (v9 : P.lt 7 0 2 = false) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause255 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 hp v12 v13
  · exact clause156 P h v10 v12 v9 hp v7

private theorem clause307 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v0 v1 v2 v3 hp
  · exact clause157 P h v5 v6 v4 hp v3

private theorem clause308 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 2 = true) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = false) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v4 v5 v8 v9 hp
  · exact clause254 P h v0 v1 v2 v3 v6 v7 v8 v9 v10 v11 v12 hp v13 v14

private theorem clause309 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v0 v1 v2 v3 hp
  · exact clause299 P h v0 v1 v3 v4 v5 v6 hp v7 v8

private theorem clause310 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v0 v1 v2 v3 hp
  · exact clause300 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9

private theorem clause311 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 0 1 = false) (v6 : P.lt 4 1 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.lt 6 2 4 = false) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = 1) (v18 : P.sgn 2 6 = -1) (v19 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v5 v6 v10 v11 hp
  · exact clause301 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp v16 v17 v18 v19

private theorem clause312 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v1 v2 v3 v4 hp
  · exact clause302 P h v0 v1 v2 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause313 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v0 v1 v2 v3 hp
  · exact clause303 P h v0 v1 v3 v4 v5 hp v6 v7

private theorem clause314 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause225 P h v1 v2 v3 v4 hp
  · exact clause304 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause315 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause1 P h hp v0 v1
  · exact clause122 P h hp v3 v4 v2

private theorem clause317 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause28 P h v2 v3 v1 v4 hp v0
  · exact clause29 P h v2 v3 v1 v4 hp

private theorem clause318 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause38 P h v0 v1 v2 hp
  · exact clause123 P h hp v2 v3 v0

private theorem clause319 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause119 P h hp v1 v5 v6 v7 v2
  · exact clause29 P h v3 v4 v0 v5 hp

private theorem clause320 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause119 P h hp v2 v6 v7 v8 v3
  · exact clause30 P h v4 v5 v1 v6 hp v0

private theorem clause321 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 5 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause216 P h hp v0 v1 v3 v4 v5
  · exact clause122 P h hp v4 v6 v2

private theorem clause326 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 0 3 = false) (v10 : P.lt 6 2 3 = false) (v11 : P.lt 6 2 4 = false) (v12 : P.lt 7 1 2 = false) (v13 : P.lt 7 0 2 = false) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 0 6 = 1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause291 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v16 v17 v18 v19 v20 v21
  · exact clause122 P h hp v15 v22 v9

private theorem clause327 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause14 P h hp v0 v1
  · exact clause32 P h hp v1 v2

private theorem clause328 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause31 P h hp v1 v2
  · exact clause13 P h hp v0 v1

private theorem clause329 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause33 P h hp v2 v1 v3 v4 v5
  · exact clause13 P h hp v0 v1

private theorem clause330 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause34 P h hp v2 v1 v3 v4 v5
  · exact clause13 P h hp v0 v1

private theorem clause331 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause35 P h hp v1 v0 v2 v3 v4
  · exact clause32 P h hp v0 v3

private theorem clause332 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause305 P h hp v0 v2 v3 v4 v5 v6
  · exact clause13 P h hp v0 v1

private theorem clause334 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 1 2 = true) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = false) (v9 : P.lt 7 0 2 = false) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause306 P h v0 v1 v2 hp v3 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause13 P h hp v3 v4

private theorem clause336 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause307 P h hp v0 v2 v3 v4 v5 v6
  · exact clause13 P h hp v0 v1

private theorem clause337 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause307 P h hp v0 v2 v3 v4 v6 v7
  · exact clause32 P h hp v1 v5

private theorem clause338 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 2 = true) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = false) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause308 P h v0 v1 v2 v3 hp v4 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause13 P h hp v4 v5

private theorem clause340 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause309 P h hp v0 v2 v3 v4 v5 v6 v7 v8
  · exact clause13 P h hp v0 v1

private theorem clause342 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause310 P h hp v0 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause32 P h hp v1 v5

private theorem clause343 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 6 2 3 = true) (v9 : P.lt 6 2 4 = false) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = 1) (v18 : P.sgn 2 6 = -1) (v19 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause311 P h v0 v1 v2 v3 v4 hp v5 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
  · exact clause13 P h hp v5 v6

private theorem clause344 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause312 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause32 P h hp v2 v7

private theorem clause345 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause313 P h hp v0 v2 v3 v4 v5 v6 v7
  · exact clause32 P h hp v1 v5

private theorem clause346 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause314 P h v0 hp v1 v3 v4 v5 v6 v7
  · exact clause13 P h hp v1 v2

private theorem clause348 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause268 P h v1 v2 hp v4 v9
  · exact clause86 P h hp v5 v3 v4 v6 v8 v7 v0

private theorem clause349 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause268 P h v0 v1 hp v3 v8
  · exact clause87 P h hp v4 v2 v5 v7 v6

private theorem clause350 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 6 2 4 = false) (v9 : P.lt 7 0 1 = false) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 3 = false) (v12 : P.lt 7 2 3 = false) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 6 = -1) (v15 : P.sgn 2 4 = 1) (v16 : P.sgn 2 7 = 1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause269 P h v1 v3 v4 v7 hp v8 v17
  · exact clause343 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18

private theorem clause351 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause273 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause270 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause352 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 6 2 4 = false) (v11 : P.lt 7 1 2 = false) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 2 3 = true) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 2 4 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 6 = 1) (v19 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause290 P h v0 v1 v2 v3 v4 v5 v6 v8 v9 hp v10 v11 v12 v14 v15 v16 v17 v18 v19
  · exact clause87 P h hp v13 v7 v15 v18 v16

private theorem clause355 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 0 3 = false) (v10 : P.lt 6 2 4 = false) (v11 : P.lt 7 1 2 = false) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 2 3 = true) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 0 6 = 1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause326 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v14 v15 v16 v17 v18 v19 v20 v21 v22
  · exact clause87 P h hp v13 v6 v17 v20 v18

private theorem clause356 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause90 P h v4 hp v6 v8 v9 v0 v7 v1
  · exact clause349 P h v2 v3 v4 hp v5 v6 v7 v9 v10

private theorem clause357 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause272 P h v1 v3 v4 v5 hp v7 v11
  · exact clause91 P h v6 hp v7 v9 v10 v0 v8 v2

private theorem clause358 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause272 P h v0 v1 v2 v3 hp v6 v9
  · exact clause348 P h v1 v2 v3 v4 hp v5 v6 v7 v8 v9

private theorem clause359 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 6 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = 1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause350 P h v0 v2 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14 v15 v16 v17 v19 v20
  · exact clause91 P h v9 hp v16 v18 v19 v1 v17 v3

private theorem clause360 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause351 P h v0 v1 v3 v4 v5 hp v9 v10
  · exact clause348 P h v2 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause361 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 7 1 2 = false) (v11 : P.lt 7 0 2 = false) (v12 : P.lt 7 2 3 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause352 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14 v15 v16 v17 v18
  · exact clause349 P h v4 v5 v7 hp v12 v14 v15 v17 v18

private theorem clause364 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 0 3 = false) (v10 : P.lt 7 1 2 = false) (v11 : P.lt 7 0 2 = false) (v12 : P.lt 7 2 3 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 0 6 = 1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 6 = 1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause355 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
  · exact clause349 P h v3 v4 v6 hp v12 v16 v17 v19 v20

private theorem clause365 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause204 P h hp v0 v1 v2 v4 v5 v6 v7
  · exact clause321 P h hp v0 v3 v5 v6 v7 v8

private theorem clause366 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 4 2 6 = false) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 0 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 0 6 = -1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause251 P h hp v0 v1 v3 v4 v9 v12 v14
  · exact clause285 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause367 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 5 0 3 = false) (v11 : P.lt 7 1 2 = false) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 2 3 = true) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 5 = -1) (v17 : P.sgn 0 6 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = 1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause361 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v18 v19 v20 v21 v22
  · exact clause321 P h hp v0 v10 v15 v16 v17 v23

private theorem clause369 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 5 0 3 = false) (v11 : P.lt 7 1 2 = false) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 2 3 = true) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 0 6 = 1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause361 P h hp v0 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v17 v18 v19 v20 v21
  · exact clause364 P h hp v1 v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause370 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 3 6 7 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 0 2 = false) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 5 = 1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = 1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = -1) (v21 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause219 P h v0 v2 v4 v15 v16 hp v19
  · exact clause359 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp v17 v18 v19 v20 v21

private theorem clause371 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 5 1 2 = false) (v11 : P.lt 5 0 2 = false) (v12 : P.lt 7 0 1 = false) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 2 = false) (v15 : P.lt 7 0 3 = false) (v16 : P.lt 7 2 3 = false) (v17 : P.sgn 0 7 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = 1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = -1) (v22 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause277 P h v5 v6 v10 v11 v13 v14 hp v19 v20 v21
  · exact clause359 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v12 v13 v15 v16 v17 hp v18 v19 v20 v21 v22

private theorem clause372 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 0 3 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 0 5 = -1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = -1) (v16 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause277 P h v1 v2 v5 v6 v8 v9 hp v13 v14 v15
  · exact clause365 P h v0 v3 v4 v7 v10 v11 v12 hp v16

private theorem clause373 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 3 6 7 = false) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 4 2 6 = false) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 0 3 = false) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 2 7 = 1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause219 P h v0 v2 v4 v13 v14 hp v16
  · exact clause366 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v15 v17

private theorem clause375 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 5 0 3 = false) (v12 : P.lt 7 1 2 = false) (v13 : P.lt 7 0 2 = false) (v14 : P.lt 7 2 3 = true) (v15 : P.sgn 0 4 = -1) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = 1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause369 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17 hp v18 v19 v20 v21 v22 v23
  · exact clause367 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 hp v18 v19 v20 v21 v22 v23

private theorem clause376 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause12 P h v0 hp v1
  · exact clause179 P h v1 hp v2

private theorem clause377 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause168 P h v0 v1 v3 hp v4 v5
  · exact clause11 P h v2 hp v3

private theorem clause378 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause169 P h v0 v1 v2 hp v4 v5 v3
  · exact clause179 P h v2 hp v5

private theorem clause379 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause170 P h v0 v1 v2 hp v4 v5 v3
  · exact clause179 P h v2 hp v5

private theorem clause380 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause178 P h v1 hp v2
  · exact clause11 P h v0 hp v1

private theorem clause381 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = false) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause267 P h v0 v1 v2 hp v4
  · exact clause11 P h v2 hp v3

private theorem clause382 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause267 P h v0 v1 v2 hp v4
  · exact clause179 P h v3 hp v5

private theorem clause383 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause271 P h v0 v1 v2 hp v4 v5 v6
  · exact clause179 P h v3 hp v6

private theorem clause384 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause356 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause179 P h v3 hp v10

private theorem clause385 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause357 P h v0 v1 v2 v3 v4 hp v6 v7 v8 v9 v10 v11
  · exact clause179 P h v5 hp v11

private theorem clause386 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause358 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9
  · exact clause179 P h v3 hp v9

private theorem clause387 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 2 6 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause360 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10
  · exact clause179 P h v4 hp v10

private theorem clause388 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 3 5 7 = true) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 0 2 = false) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 5 = 1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = 1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = -1) (v21 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause370 P h v0 v1 v2 v3 v4 v5 v6 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
  · exact clause179 P h v7 hp v21

private theorem clause389 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 5 1 2 = false) (v11 : P.lt 5 0 2 = false) (v12 : P.lt 7 0 1 = false) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 2 = false) (v15 : P.lt 7 0 3 = false) (v16 : P.lt 7 2 3 = false) (v17 : P.sgn 0 7 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = 1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = -1) (v22 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause371 P h v0 v1 v2 v3 v4 v5 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
  · exact clause179 P h v6 hp v22

private theorem clause391 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 0 3 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 0 5 = -1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = -1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause372 P h v0 v1 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17
  · exact clause179 P h v2 hp v16

private theorem clause393 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 3 5 7 = true) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 4 2 6 = false) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 0 3 = false) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 2 7 = 1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause373 P h v0 v1 v2 v3 v4 v5 v6 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause179 P h v7 hp v18

private theorem clause396 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 5 0 3 = false) (v12 : P.lt 7 1 2 = false) (v13 : P.lt 7 0 2 = false) (v14 : P.lt 7 2 3 = true) (v15 : P.sgn 0 4 = -1) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = 1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause375 P h v0 v1 v2 v3 v4 v5 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
  · exact clause179 P h v6 hp v22

private theorem clause397 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause18 P h v0 hp v1
  · exact clause115 P h v2 v4 v3 hp

private theorem clause403 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause79 P h hp v2 v3
  · exact clause17 P h v0 hp v1

private theorem clause404 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause79 P h hp v3 v4
  · exact clause113 P h v2 v5 v1 v4 v0 hp

private theorem clause405 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause79 P h hp v1 v2
  · exact clause115 P h v0 v3 v2 hp

private theorem clause406 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause79 P h hp v1 v2
  · exact clause125 P h v0 v2 v3 hp

private theorem clause409 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause80 P h hp v1 v2
  · exact clause124 P h v0 v2 v3 hp

private theorem clause410 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause80 P h hp v1 v2
  · exact clause126 P h v0 v2 v3 hp

private theorem clause411 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause80 P h hp v4 v5
  · exact clause129 P h v0 v1 v2 v3 v5 v6 hp

private theorem clause415 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause81 P h hp v1 v2 v0
  · exact clause125 P h v0 v2 v3 hp

private theorem clause420 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause127 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause128 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause421 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause133 P h hp v2 v5
  · exact clause377 P h v0 v1 hp v2 v3 v4

private theorem clause422 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause133 P h hp v0 v2
  · exact clause380 P h hp v0 v1

private theorem clause423 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause133 P h hp v2 v4
  · exact clause381 P h v0 v1 hp v2 v3

private theorem clause427 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause133 P h hp v2 v5
  · exact clause411 P h v0 v1 hp v2 v3 v4 v5

private theorem clause428 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v2 v4
  · exact clause130 P h v0 v1 hp v2 v3 v5

private theorem clause429 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v0 v1
  · exact clause134 P h hp v0 v2

private theorem clause430 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v2 v4
  · exact clause382 P h v0 v1 hp v2 v3 v4

private theorem clause431 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v2 v5
  · exact clause383 P h v0 v1 hp v2 v3 v4 v5

private theorem clause432 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v2 v9
  · exact clause384 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause433 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v4 v10
  · exact clause385 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10

private theorem clause434 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v2 v8
  · exact clause386 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause435 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v3 v9
  · exact clause387 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause436 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 5 = 1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = 1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v6 v20
  · exact clause388 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause437 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 1 2 = true) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 2 = false) (v14 : P.lt 7 0 3 = false) (v15 : P.lt 7 2 3 = false) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = 1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = -1) (v21 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v5 v21
  · exact clause389 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause438 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 5 = -1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v1 v15
  · exact clause391 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause439 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 4 2 6 = false) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 0 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 6 = -1) (v17 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v6 v17
  · exact clause393 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17

private theorem clause441 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 5 0 3 = false) (v11 : P.lt 7 1 2 = false) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 2 3 = true) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 5 = -1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v5 v21
  · exact clause396 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause442 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause376 P h hp v2 v4
  · exact clause420 P h v0 v1 hp v2 v3 v5

private theorem clause443 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 5 = -1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause315 P h hp v0 v6 v11 v16
  · exact clause438 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause444 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 0 3 = false) (v10 : P.lt 7 1 2 = false) (v11 : P.lt 7 0 2 = false) (v12 : P.lt 7 2 3 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 6 = 1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause315 P h hp v0 v9 v15 v21
  · exact clause441 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause446 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 1 2 = true) (v7 : P.lt 5 0 2 = true) (v8 : P.lt 5 0 3 = true) (v9 : P.lt 7 0 1 = false) (v10 : P.lt 7 1 2 = false) (v11 : P.lt 7 0 2 = false) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause334 P h hp v2 v3 v4 v5 v6 v7 v9 v10 v11 v13 v14 v15 v16
  · exact clause320 P h hp v0 v1 v8 v12 v13 v14 v16 v17

private theorem clause447 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 2 = true) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause338 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15
  · exact clause317 P h hp v0 v11 v12 v13

private theorem clause448 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 5 0 3 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 4 = -1) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 0 5 = 1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = 1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = -1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause436 P h hp v0 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v16 v17 v18 v19 v20 v21 v22
  · exact clause320 P h hp v0 v1 v10 v15 v16 v17 v20 v23

private theorem clause449 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 4 2 6 = false) (v9 : P.lt 5 0 3 = true) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 0 3 = false) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 2 7 = 1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause439 P h hp v0 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v15 v16 v17 v18
  · exact clause320 P h hp v0 v1 v9 v12 v13 v14 v16 v19

private theorem clause451 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = false) (v8 : P.lt 5 0 3 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 0 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = 1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause88 P h v7 v14 v16 v1 v17 hp
  · exact clause449 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15 v16 v17 v18 v19

private theorem clause452 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause431 P h v0 hp v3 v4 v5 v6
  · exact clause7 P h hp v2 v1

private theorem clause454 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 2 = false) (v8 : P.lt 5 0 3 = false) (v9 : P.lt 7 1 2 = false) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 2 3 = true) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 2 4 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 6 = 1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause432 P h hp v2 v3 v5 v11 v15 v16 v17 v18 v19
  · exact clause444 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause456 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause435 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause434 P h hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause457 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = 1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause437 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
  · exact clause433 P h v1 hp v2 v3 v4 v7 v16 v17 v18 v19 v20

private theorem clause458 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 1 2 = true) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 0 3 = true) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 5 = 1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = 1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = -1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause448 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
  · exact clause433 P h v2 hp v3 v4 v5 v8 v17 v18 v19 v20 v21

private theorem clause459 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 2 = false) (v8 : P.lt 5 0 3 = false) (v9 : P.lt 7 1 2 = false) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 2 3 = true) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 2 4 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 6 = 1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause89 P h hp v15 v17 v1 v18 v2
  · exact clause454 P h v0 v1 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause460 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 0 3 = false) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 4 = -1) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = 1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = -1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause443 P h v0 v4 v6 hp v7 v8 v9 v11 v12 v15 v16 v17 v19 v20 v21 v22 v23
  · exact clause457 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v10 v11 v12 v13 v14 v16 v18 v19 v20 v21 v22

private theorem clause461 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 5 0 3 = true) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 4 = -1) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 0 5 = 1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = 1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = -1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause451 P h v0 v1 v2 v3 v5 v6 v8 hp v9 v12 v13 v15 v16 v17 v18 v19 v20 v21 v22 v23
  · exact clause458 P h v0 v1 v2 v3 v4 v6 v7 v8 hp v9 v10 v11 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23

private theorem clause462 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause456 P h v1 v2 v4 hp v5 v6 v7 v8 v9
  · exact clause452 P h v0 v2 v3 v4 hp v6 v9

private theorem clause463 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 3 5 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause92 P h v5 v4 v1 hp v2
  · exact clause423 P h v0 v2 v3 hp v6

private theorem clause465 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 3 5 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause94 P h v5 v4 hp v0 v1
  · exact clause423 P h v0 v2 v3 hp v6

private theorem clause466 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause265 P h v3 v4 v5 v6 v7 v8 hp
  · exact clause423 P h v0 v1 v2 hp v9

private theorem clause467 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause92 P h v5 v4 v1 hp v2
  · exact clause430 P h v0 v2 v3 hp v6

private theorem clause468 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause93 P h v5 v4 v1 hp v0
  · exact clause430 P h v0 v2 v3 hp v6

private theorem clause469 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause94 P h v5 v4 hp v0 v1
  · exact clause430 P h v0 v2 v3 hp v6

private theorem clause470 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause265 P h v3 v4 v5 v6 v7 v8 hp
  · exact clause430 P h v0 v1 v2 hp v9

private theorem clause471 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 0 3 = false) (v10 : P.lt 7 1 2 = false) (v11 : P.lt 7 0 2 = false) (v12 : P.lt 7 2 3 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause459 P h v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 hp v19 v20
  · exact clause430 P h v2 v4 v5 hp v19

private theorem clause472 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause462 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8
  · exact clause430 P h v1 v3 v4 hp v8

private theorem clause473 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 0 3 = false) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 4 = -1) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = 1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause93 P h v20 v19 v2 hp v1
  · exact clause460 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 hp v21 v22

private theorem clause474 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = false) (v9 : P.lt 5 0 3 = true) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = false) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 4 = -1) (v16 : P.sgn 0 7 = -1) (v17 : P.sgn 0 5 = 1) (v18 : P.sgn 2 4 = 1) (v19 : P.sgn 2 7 = 1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause93 P h v20 v19 v3 hp v2
  · exact clause461 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 hp v21 v22

private theorem clause476 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 5 0 3 = true) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = false) (v10 : P.lt 7 0 2 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause70 P h v6 v10 hp v9 v15 v14
  · exact clause446 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause477 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause447 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause71 P h v6 v9 hp v8 v14 v13

private theorem clause479 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause466 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause69 P h v3 v5 hp v4 v7 v6

private theorem clause481 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause470 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause69 P h v3 v5 hp v4 v7 v6

private theorem clause482 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 1 2 = true) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 0 3 = false) (v10 : P.lt 7 1 2 = false) (v11 : P.lt 7 0 2 = false) (v12 : P.lt 7 2 3 = true) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause471 P h v0 v1 v2 v3 v4 v5 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
  · exact clause63 P h v7 v8 v6 hp v16 v18

private theorem clause483 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 0 2 = false) (v8 : P.lt 5 0 3 = false) (v9 : P.lt 7 0 1 = false) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = false) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 5 = -1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = 1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause473 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
  · exact clause63 P h v6 v7 v5 hp v17 v19

private theorem clause484 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause27 P h v2 v3 hp v4
  · exact clause158 P h hp v0 v3 v5 v1 v6

private theorem clause485 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 0 2 = false) (v8 : P.lt 5 0 3 = false) (v9 : P.lt 7 1 2 = false) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 2 3 = true) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 2 4 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause27 P h v12 v13 hp v14
  · exact clause482 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19

private theorem clause486 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 0 3 = false) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 0 3 = false) (v12 : P.lt 7 2 3 = false) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = 1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause27 P h v13 v14 hp v15
  · exact clause483 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause487 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause39 P h v0 v1 v2 hp
  · exact clause163 P h hp v2 v3 v0

private theorem clause488 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 1 2 = true) (v7 : P.lt 4 0 2 = false) (v8 : P.lt 5 0 3 = true) (v9 : P.lt 7 0 1 = false) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = false) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 4 = -1) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 0 5 = 1) (v17 : P.sgn 2 4 = 1) (v18 : P.sgn 2 7 = 1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause319 P h hp v0 v8 v14 v15 v16 v19 v21
  · exact clause474 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause489 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 0 3 = true) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = false) (v9 : P.lt 7 0 2 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause319 P h hp v0 v6 v10 v11 v12 v14 v15
  · exact clause476 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause490 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 3 = true) (v7 : P.lt 7 2 3 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause344 P h hp v1 v2 v3 v4 v6 v7 v8 v9 v10 v12
  · exact clause158 P h hp v0 v9 v11 v5 v12

private theorem clause491 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = -1) (v15 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause477 P h hp v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause158 P h hp v2 v11 v13 v9 v15

private theorem clause492 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v0 hp v3
  · exact clause64 P h v0 v2 hp v1 v3 v4

private theorem clause493 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v0 hp v3
  · exact clause65 P h v0 v2 hp v1 v3 v4

private theorem clause494 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v0 hp v2
  · exact clause328 P h hp v0 v1

private theorem clause495 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v0 hp v5
  · exact clause329 P h hp v0 v1 v2 v3 v4

private theorem clause496 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v0 hp v5
  · exact clause330 P h hp v0 v1 v2 v3 v4

private theorem clause497 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v0 hp v5
  · exact clause332 P h hp v0 v1 v2 v3 v4 v6

private theorem clause498 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v0 hp v5
  · exact clause336 P h hp v0 v1 v2 v3 v4 v6

private theorem clause499 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v0 hp v6
  · exact clause340 P h hp v0 v1 v2 v3 v4 v5 v7 v8

private theorem clause500 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v1 hp v5
  · exact clause346 P h v0 hp v1 v2 v3 v4 v6 v7

private theorem clause501 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 0 3 = false) (v8 : P.lt 7 1 2 = false) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 2 3 = true) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 0 5 = -1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v5 hp v14
  · exact clause485 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18

private theorem clause502 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 0 3 = false) (v11 : P.lt 7 2 3 = false) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 2 4 = 1) (v16 : P.sgn 2 7 = 1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v4 hp v15
  · exact clause486 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19

private theorem clause503 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 0 3 = false) (v12 : P.lt 7 2 3 = false) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 0 5 = 1) (v16 : P.sgn 2 4 = 1) (v17 : P.sgn 2 7 = 1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v6 hp v16
  · exact clause488 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause504 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 7 0 1 = false) (v7 : P.lt 7 1 2 = false) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v3 hp v12
  · exact clause489 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v13 v14 v15

private theorem clause505 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 7 0 1 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = -1) (v15 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause61 P h v4 hp v12
  · exact clause491 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v13 v14 v15

private theorem clause506 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h hp v0 v1
  · exact clause62 P h v0 hp v2

private theorem clause507 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h hp v0 v3
  · exact clause66 P h v0 v2 hp v1 v4 v5

private theorem clause508 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h hp v0 v3
  · exact clause67 P h v0 v2 hp v1 v4 v5

private theorem clause509 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h hp v0 v3
  · exact clause68 P h v0 v2 hp v1 v4 v5

private theorem clause511 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h hp v0 v4
  · exact clause337 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause513 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h hp v0 v4
  · exact clause342 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause514 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h hp v0 v4
  · exact clause345 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause516 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause327 P h hp v1 v7
  · exact clause490 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause517 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause37 P h v1 v2 hp
  · exact clause112 P h hp v4 v1 v3 v0

private theorem clause518 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause37 P h v1 v2 hp
  · exact clause114 P h hp v4 v3 v0

private theorem clause519 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause117 P h hp v3 v1 v2
  · exact clause114 P h hp v3 v2 v0

private theorem clause520 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause397 P h v0 v1 hp v3 v4
  · exact clause318 P h v1 v2 hp v4

private theorem clause521 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.lt 7 0 1 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = false) (v11 : P.lt 7 0 3 = false) (v12 : P.lt 7 2 3 = false) (v13 : P.sgn 0 4 = -1) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 2 4 = 1) (v16 : P.sgn 2 7 = 1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause503 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v15 v16 v17 v18 v19
  · exact clause318 P h v7 v13 hp v19

private theorem clause522 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 7 0 1 = false) (v7 : P.lt 7 1 2 = false) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause504 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14
  · exact clause318 P h v5 v9 hp v14

private theorem clause523 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause405 P h hp v2 v3 v4
  · exact clause404 P h v0 v1 hp v2 v3 v4

private theorem clause524 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause37 P h v1 v3 hp
  · exact clause484 P h v0 v2 v3 v4 hp v5 v6

private theorem clause525 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause116 P h hp v9 v2 v7 v1
  · exact clause484 P h v0 v3 v4 v5 hp v6 v8

private theorem clause526 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause117 P h hp v8 v1 v6
  · exact clause484 P h v0 v2 v3 v4 hp v5 v7

private theorem clause527 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 7 0 1 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 5 = -1) (v14 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause505 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14
  · exact clause484 P h v2 v8 v9 v10 hp v12 v14

private theorem clause528 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 0 3 = false) (v8 : P.lt 7 1 2 = false) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 2 3 = true) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause37 P h v7 v11 hp
  · exact clause501 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v16 v17

private theorem clause529 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 0 3 = false) (v11 : P.lt 7 2 3 = false) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = 1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause37 P h v6 v12 hp
  · exact clause502 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14 v15 v16 v17 v18

private theorem clause530 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause23 P h hp v1 v2
  · exact clause331 P h v0 hp v2 v3 v4

private theorem clause531 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause23 P h hp v1 v2
  · exact clause496 P h v0 hp v2 v3 v4 v5

private theorem clause532 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause497 P h v0 hp v1 v2 v3 v4 v5
  · exact clause22 P h hp v1 v2

private theorem clause533 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause498 P h v0 hp v1 v2 v3 v4 v5
  · exact clause22 P h hp v1 v2

private theorem clause534 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause499 P h v0 hp v1 v3 v4 v5 v6 v7 v8
  · exact clause22 P h hp v1 v2

private theorem clause536 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause500 P h v0 v1 hp v2 v4 v7 v8 v9
  · exact clause496 P h v1 hp v3 v5 v6 v7

private theorem clause538 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause511 P h v0 hp v1 v2 v3 v4 v5
  · exact clause22 P h hp v1 v2

private theorem clause540 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause513 P h v0 hp v1 v3 v4 v5 v6 v7 v8
  · exact clause22 P h hp v1 v2

private theorem clause541 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause514 P h v0 hp v1 v3 v4 v5 v6
  · exact clause22 P h hp v1 v2

private theorem clause545 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause516 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause22 P h hp v2 v3

private theorem clause546 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 0 3 = false) (v11 : P.lt 7 2 3 = false) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = 1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause521 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
  · exact clause22 P h hp v8 v9

private theorem clause547 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 7 1 2 = false) (v7 : P.lt 7 0 2 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause522 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause495 P h v3 hp v7 v8 v9 v10

private theorem clause548 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause527 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause22 P h hp v6 v7

private theorem clause549 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.lt 7 0 3 = false) (v10 : P.lt 7 2 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause529 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause22 P h hp v7 v8

private theorem clause550 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause9 P h v0 hp v1
  · exact clause465 P h v0 v1 hp v2 v3 v4 v5

private theorem clause551 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause9 P h v0 hp v1
  · exact clause469 P h v0 v1 hp v2 v3 v4 v5

private theorem clause552 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause9 P h v1 hp v2
  · exact clause472 P h v0 v1 v3 hp v4 v5 v6 v7 v8

private theorem clause555 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause9 P h v0 hp v1
  · exact clause548 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause556 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause378 P h v1 hp v2 v3 v4 v5
  · exact clause8 P h v0 hp v1

private theorem clause557 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause378 P h v1 hp v2 v3 v4 v6
  · exact clause467 P h v0 v1 hp v2 v4 v5 v6

private theorem clause558 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause378 P h v1 hp v2 v6 v7 v9
  · exact clause481 P h v0 hp v2 v3 v4 v5 v7 v8 v9

private theorem clause559 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause379 P h v1 hp v2 v3 v4 v5
  · exact clause8 P h v0 hp v1

private theorem clause560 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause379 P h v1 hp v2 v3 v4 v6
  · exact clause467 P h v0 v1 hp v2 v4 v5 v6

private theorem clause562 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 0 3 = false) (v8 : P.lt 7 1 2 = false) (v9 : P.lt 7 0 2 = false) (v10 : P.lt 7 2 3 = true) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause379 P h v2 hp v4 v10 v14 v16
  · exact clause528 P h v0 v1 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17

private theorem clause563 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 7 1 2 = false) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 2 3 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause379 P h v1 hp v2 v8 v12 v14
  · exact clause547 P h v0 v1 hp v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v15

private theorem clause564 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause421 P h v1 hp v2 v3 v4 v5
  · exact clause8 P h v0 hp v1

private theorem clause565 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause421 P h v1 hp v2 v3 v5 v6
  · exact clause463 P h v0 v1 hp v2 v3 v4 v6

private theorem clause566 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause421 P h v1 hp v2 v6 v8 v9
  · exact clause479 P h v0 hp v2 v3 v4 v5 v6 v7 v9

private theorem clause567 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 3 = true) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.lt 7 0 3 = false) (v10 : P.lt 7 2 3 = false) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause546 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause468 P h v1 v2 hp v4 v14 v15 v16

private theorem clause568 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause24 P h v0 v1 hp
  · exact clause40 P h hp v2 v3

private theorem clause569 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause24 P h v0 v1 hp
  · exact clause149 P h v2 v4 hp v3 v0 v1

private theorem clause570 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause146 P h v2 v4 hp v3
  · exact clause25 P h v0 v1 hp

private theorem clause571 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause146 P h v1 v3 hp v2
  · exact clause40 P h hp v0 v1

private theorem clause572 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause147 P h v3 v5 hp v4 v0 v1
  · exact clause40 P h hp v2 v3

private theorem clause573 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause147 P h v6 v9 hp v8 v3 v4
  · exact clause545 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause574 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause148 P h v2 v4 hp v3 v0
  · exact clause40 P h hp v1 v2

private theorem clause575 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause153 P h v2 v4 hp v3 v0 v1
  · exact clause25 P h v0 v1 hp

private theorem clause577 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause487 P h hp v1 v2 v4
  · exact clause154 P h v2 v4 hp v3 v0

private theorem clause578 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause487 P h hp v2 v3 v5
  · exact clause155 P h v3 v5 hp v4 v0 v1

private theorem clause579 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause534 P h v0 v1 v2 hp v3 v5 v6 v7 v8
  · exact clause40 P h hp v4 v5

private theorem clause580 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause540 P h v0 v1 v2 hp v4 v5 v6 v7 v8
  · exact clause25 P h v2 v3 hp

private theorem clause581 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.lt 7 2 3 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause549 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause25 P h v8 v9 hp

private theorem clause582 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 5 0 3 = true) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.lt 7 2 3 = false) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause567 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause25 P h v8 v9 hp

private theorem clause583 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause56 P h v2 v3 v1 v4 hp v0
  · exact clause6 P h hp v0 v1

private theorem clause585 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause59 P h v2 v3 v1 v4 hp v0
  · exact clause410 P h hp v2 v4 v5

private theorem clause591 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause406 P h hp v2 v4 v5
  · exact clause57 P h v2 v3 v1 v4 hp v0

private theorem clause593 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause409 P h hp v2 v4 v5
  · exact clause60 P h v2 v3 v1 v4 hp v0

private theorem clause595 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause415 P h hp v2 v3 v4
  · exact clause6 P h hp v0 v1

private theorem clause596 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.lt 7 1 2 = false) (v8 : P.lt 7 0 2 = false) (v9 : P.lt 7 2 3 = true) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause415 P h hp v12 v14 v16
  · exact clause562 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause597 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 0 3 = true) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 2 3 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause415 P h hp v10 v12 v14
  · exact clause563 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause598 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause415 P h hp v11 v13 v15
  · exact clause582 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause599 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause552 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause6 P h hp v1 v2

private theorem clause600 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause403 P h v0 hp v1 v2
  · exact clause519 P h v0 hp v2 v3

private theorem clause601 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause403 P h v0 hp v1 v2
  · exact clause523 P h v0 hp v1 v2 v3

private theorem clause602 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause517 P h v3 hp v7 v11 v13
  · exact clause597 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause603 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause517 P h v5 hp v9 v13 v15
  · exact clause598 P h v0 v1 v2 v3 v4 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause604 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause518 P h v0 hp v1 v2 v3
  · exact clause519 P h v0 hp v2 v3

private theorem clause606 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause524 P h v0 hp v2 v3 v4 v5 v7
  · exact clause525 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause607 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause524 P h v0 hp v1 v2 v3 v4 v6
  · exact clause526 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause608 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause581 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause520 P h v5 hp v9 v13 v15

private theorem clause610 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 7 1 2 = false) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 2 3 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause596 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause520 P h v5 hp v9 v13 v15

private theorem clause614 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause558 P h v0 v1 v2 hp v3 v4 v5 v7 v8 v9
  · exact clause601 P h hp v6 v8 v10

private theorem clause615 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause566 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9
  · exact clause600 P h hp v5 v7 v9

private theorem clause616 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause566 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9
  · exact clause604 P h hp v5 v7 v9

private theorem clause617 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause606 P h v2 hp v5 v6 v7 v9 v10 v11 v12
  · exact clause555 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause618 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause608 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause603 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause619 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 2 3 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause610 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause602 P h v1 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause620 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause550 P h hp v0 v1 v3 v4 v5
  · exact clause427 P h hp v0 v1 v2 v4 v5

private theorem clause621 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause551 P h hp v0 v1 v2 v3 v4
  · exact clause428 P h hp v0 v1 v3 v4 v5

private theorem clause622 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause557 P h hp v0 v1 v2 v3 v4 v5
  · exact clause556 P h hp v0 v1 v2 v3 v5

private theorem clause623 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause560 P h hp v0 v1 v2 v3 v4 v5
  · exact clause559 P h hp v0 v1 v2 v3 v5

private theorem clause624 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause565 P h hp v0 v1 v2 v3 v4 v5
  · exact clause564 P h hp v0 v1 v2 v4 v5

private theorem clause625 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause599 P h hp v0 v1 v2 v3 v4 v5 v7
  · exact clause428 P h hp v0 v2 v6 v7 v8

private theorem clause626 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause614 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause442 P h hp v0 v1 v7 v8 v9

private theorem clause627 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause615 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause564 P h hp v0 v1 v5 v7 v8

private theorem clause628 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause616 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause564 P h hp v0 v1 v5 v7 v8

private theorem clause629 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause617 P h hp v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause427 P h hp v0 v2 v8 v10 v12

private theorem clause630 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause618 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause442 P h hp v0 v2 v11 v12 v13

private theorem clause631 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause619 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause442 P h hp v0 v2 v11 v12 v13

private theorem clause632 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause97 P h v3 v4 hp
  · exact clause621 P h v0 hp v1 v2 v3 v4

private theorem clause633 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause97 P h v4 v5 hp
  · exact clause622 P h v0 hp v1 v2 v3 v4

private theorem clause634 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause97 P h v4 v5 hp
  · exact clause623 P h v0 hp v1 v2 v3 v4

private theorem clause635 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause97 P h v6 v7 hp
  · exact clause625 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause636 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause97 P h v7 v8 hp
  · exact clause626 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause637 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause97 P h v11 v12 hp
  · exact clause630 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause638 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause97 P h v11 v12 hp
  · exact clause631 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause639 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 3 7 = 1) (v1 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause422 P h hp v0 v1
  · exact clause429 P h hp v0 v1

private theorem clause640 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause620 P h v0 hp v1 v2 v3 v5
  · exact clause96 P h v4 v5 hp

private theorem clause641 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause624 P h v0 hp v1 v2 v3 v4
  · exact clause96 P h v3 v4 hp

private theorem clause642 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause627 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause96 P h v6 v7 hp

private theorem clause643 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause628 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause96 P h v6 v7 hp

private theorem clause644 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause629 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause96 P h v10 v11 hp

private theorem clause645 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause585 P h hp v0 v2 v3 v4 v6
  · exact clause635 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause646 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause593 P h hp v0 v6 v7 v8 v10
  · exact clause644 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause647 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause633 P h hp v0 v1 v2 v3 v4
  · exact clause632 P h hp v1 v2 v3 v4

private theorem clause648 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause634 P h hp v0 v1 v2 v3 v4
  · exact clause632 P h hp v1 v2 v3 v4

private theorem clause649 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause636 P h hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause583 P h hp v0 v4 v5 v6

private theorem clause650 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause636 P h hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause591 P h hp v0 v4 v5 v6 v8

private theorem clause651 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause637 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause595 P h hp v0 v7 v9 v11

private theorem clause652 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause638 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause58 P h v7 v8 v9 hp

private theorem clause654 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause641 P h hp v1 v2 v3 v4
  · exact clause640 P h hp v0 v1 v2 v3 v4

private theorem clause655 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause642 P h hp v1 v2 v3 v4 v5 v6 v7
  · exact clause583 P h hp v0 v3 v4 v5

private theorem clause656 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause643 P h hp v0 v1 v2 v4 v5 v6 v7
  · exact clause58 P h v3 v4 v5 hp

private theorem clause657 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause649 P h v0 v1 v2 v3 v4 v5 hp v6 v7
  · exact clause55 P h v4 v5 v0 hp

private theorem clause658 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause655 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause55 P h v3 v4 v0 hp

private theorem clause659 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause651 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10
  · exact clause645 P h v0 v4 v7 v8 hp v9 v10

private theorem clause660 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause607 P h v0 v3 v4 v5 v7 hp v8 v9
  · exact clause646 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9

private theorem clause661 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause650 P h v0 v1 v2 v3 v4 v5 hp v6 v7
  · exact clause647 P h v3 v5 hp v6 v7

private theorem clause662 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause652 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10
  · exact clause648 P h v4 v8 hp v9 v10

private theorem clause663 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause656 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause654 P h v3 v4 hp v5 v6

private theorem clause664 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause658 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause95 P h v5 hp

private theorem clause665 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause660 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause95 P h v8 hp

private theorem clause666 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause663 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause95 P h v5 hp

private theorem clause667 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause639 P h v6 hp
  · exact clause657 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause668 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause639 P h v9 hp
  · exact clause659 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause669 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause639 P h v6 hp
  · exact clause661 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause670 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause639 P h v9 hp
  · exact clause662 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause671 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause84 P h v3 v6 v7 hp
  · exact clause573 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause673 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause85 P h v3 v6 v7 hp
  · exact clause536 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause674 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause85 P h v3 v6 v7 hp
  · exact clause670 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause675 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause165 P h hp v2 v3 v0
  · exact clause82 P h v0 v1 v2 hp

private theorem clause676 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause165 P h hp v7 v8 v3
  · exact clause665 P h hp v0 v1 v2 v4 v5 v6 v7 v8

private theorem clause677 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause664 P h hp v0 v1 v3 v4 v5
  · exact clause166 P h hp v4 v5 v2

private theorem clause678 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause667 P h hp v0 v1 v2 v3 v4 v5
  · exact clause669 P h hp v0 v1 v2 v3 v4 v5

private theorem clause679 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause668 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause167 P h hp v7 v8 v3

private theorem clause680 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause492 P h v0 hp v1 v3 v4
  · exact clause533 P h v0 hp v1 v2 v3 v4

private theorem clause681 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause492 P h v0 hp v1 v5 v6
  · exact clause579 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause682 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause492 P h v0 hp v1 v5 v6
  · exact clause676 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause683 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause492 P h v0 hp v1 v5 v6
  · exact clause679 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause684 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause507 P h v0 hp v1 v2 v4 v5
  · exact clause538 P h v0 hp v1 v2 v3 v5

private theorem clause685 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause507 P h v0 hp v1 v3 v4 v5
  · exact clause541 P h v0 hp v1 v2 v3 v4 v6

private theorem clause686 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause507 P h v0 hp v1 v3 v5 v6
  · exact clause580 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause687 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause507 P h v0 hp v1 v3 v5 v6
  · exact clause671 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause688 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause508 P h v0 hp v1 v3 v4 v5
  · exact clause677 P h hp v1 v2 v4 v5 v6

private theorem clause689 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause508 P h v0 hp v1 v3 v4 v5
  · exact clause678 P h hp v1 v2 v4 v5 v6

private theorem clause690 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause530 P h v0 hp v1 v2 v3
  · exact clause509 P h v0 hp v1 v2 v4 v5

private theorem clause692 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause531 P h v0 hp v1 v2 v3 v4
  · exact clause493 P h v0 hp v1 v4 v5

private theorem clause693 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause531 P h v0 hp v1 v2 v3 v4
  · exact clause666 P h hp v1 v2 v4 v5 v6

private theorem clause694 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause531 P h v0 hp v1 v3 v4 v5
  · exact clause673 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause695 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause674 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause532 P h v0 hp v1 v4 v5 v6

private theorem clause696 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause103 P h v1 v3 hp
  · exact clause684 P h hp v0 v1 v2 v3 v4

private theorem clause697 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause103 P h v2 v3 hp
  · exact clause685 P h hp v0 v1 v2 v3 v4 v5

private theorem clause698 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause103 P h v2 v4 hp
  · exact clause686 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause699 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause103 P h v2 v4 hp
  · exact clause687 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause700 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause103 P h v2 v3 hp
  · exact clause688 P h hp v0 v1 v2 v3 v4 v5

private theorem clause701 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause103 P h v2 v3 hp
  · exact clause689 P h hp v0 v1 v2 v3 v4 v5

private theorem clause702 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause103 P h v1 v3 hp
  · exact clause690 P h hp v0 v1 v2 v3 v4

private theorem clause704 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause494 P h hp v0 v1
  · exact clause506 P h hp v0 v1

private theorem clause705 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause680 P h hp v0 v2 v3 v4
  · exact clause102 P h v1 v3 hp

private theorem clause706 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause681 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause102 P h v2 v4 hp

private theorem clause707 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause682 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause102 P h v2 v4 hp

private theorem clause708 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause683 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause102 P h v2 v4 hp

private theorem clause709 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause692 P h hp v0 v1 v2 v3 v4
  · exact clause102 P h v1 v3 hp

private theorem clause710 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause693 P h hp v0 v1 v2 v3 v4 v5
  · exact clause102 P h v1 v3 hp

private theorem clause711 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause694 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause102 P h v2 v4 hp

private theorem clause712 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause695 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause102 P h v2 v4 hp

private theorem clause713 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v1 hp
  · exact clause83 P h v0 hp v2

private theorem clause715 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause711 P h v0 v1 v2 v3 hp v4 v5
  · exact clause83 P h v1 hp v4

private theorem clause716 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause712 P h v0 v1 v2 v3 hp v4 v5
  · exact clause83 P h v1 hp v4

private theorem clause717 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause705 P h v0 v1 v2 hp v3
  · exact clause101 P h v1 hp

private theorem clause718 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause706 P h v0 v1 v2 v3 hp v4 v5
  · exact clause101 P h v2 hp

private theorem clause719 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause707 P h v0 v1 v2 v3 hp v4 v5
  · exact clause101 P h v2 hp

private theorem clause720 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause708 P h v0 v1 v2 v3 hp v4 v5
  · exact clause101 P h v2 hp

private theorem clause721 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause709 P h v0 v1 v2 hp v3
  · exact clause101 P h v1 hp

private theorem clause722 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause710 P h v0 v1 v2 hp v3 v4
  · exact clause101 P h v1 hp

private theorem clause723 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v1 hp
  · exact clause675 P h v0 hp v2 v3

private theorem clause724 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v1 hp
  · exact clause696 P h v0 v1 v2 hp v3

private theorem clause725 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v2 hp
  · exact clause697 P h v0 v1 v2 hp v3 v4

private theorem clause726 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v2 hp
  · exact clause698 P h v0 v1 v2 v3 hp v4 v5

private theorem clause727 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v2 hp
  · exact clause699 P h v0 v1 v2 v3 hp v4 v5

private theorem clause728 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v2 hp
  · exact clause700 P h v0 v1 v2 hp v3 v4

private theorem clause729 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v2 hp
  · exact clause701 P h v0 v1 v2 hp v3 v4

private theorem clause730 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause704 P h v1 hp
  · exact clause702 P h v0 v1 v2 hp v3

private theorem clause732 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause150 P h v2 v4 v3 hp
  · exact clause568 P h v0 hp v1 v2

private theorem clause733 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause150 P h v1 v3 v2 hp
  · exact clause713 P h hp v0 v2

private theorem clause734 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause150 P h v2 v4 v3 hp
  · exact clause716 P h v0 hp v1 v2 v3 v4

private theorem clause735 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause570 P h v0 hp v2 v3 v4
  · exact clause713 P h hp v1 v3

private theorem clause736 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause575 P h v0 hp v2 v3 v4
  · exact clause713 P h hp v1 v3

private theorem clause737 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause578 P h v0 hp v1 v2 v3 v4
  · exact clause715 P h v0 hp v1 v2 v3 v4

private theorem clause738 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause719 P h v0 hp v1 v2 v3 v4
  · exact clause572 P h v0 hp v1 v2 v3 v4

private theorem clause739 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause720 P h v0 hp v1 v2 v3 v4
  · exact clause718 P h v0 hp v1 v2 v3 v4

private theorem clause740 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause723 P h hp v1 v3 v4
  · exact clause569 P h v0 hp v2 v3 v4

private theorem clause741 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause723 P h hp v1 v3 v4
  · exact clause727 P h v0 hp v1 v2 v3 v4

private theorem clause742 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause726 P h v0 hp v1 v2 v3 v4
  · exact clause725 P h v0 hp v1 v3 v4

private theorem clause743 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause728 P h v0 hp v1 v2 v3
  · exact clause713 P h hp v1 v2

private theorem clause744 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause729 P h v0 hp v1 v2 v3
  · exact clause713 P h hp v1 v2

private theorem clause745 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause577 P h v0 v1 v2 v3 hp
  · exact clause152 P h v2 hp v3 v0

private theorem clause746 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause736 P h v0 v1 v2 v3 hp
  · exact clause152 P h v2 hp v3 v0

private theorem clause747 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause732 P h v0 v1 v2 v3 hp
  · exact clause571 P h v1 v2 v3 hp

private theorem clause748 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause734 P h v0 v1 v2 v3 hp
  · exact clause571 P h v1 v2 v3 hp

private theorem clause749 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause151 P h v2 hp v3 v0
  · exact clause574 P h v0 v1 v2 v3 hp

private theorem clause750 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause737 P h v0 v1 v2 v3 hp
  · exact clause722 P h v0 v1 v2 v3 hp

private theorem clause751 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause733 P h v1 v2 v3 hp
  · exact clause735 P h v0 v1 v2 v3 hp

private theorem clause752 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause739 P h v0 v1 v2 v3 hp
  · exact clause738 P h v0 v1 v2 v3 hp

private theorem clause753 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause151 P h v2 hp v3 v0
  · exact clause740 P h v0 v1 v2 v3 hp

private theorem clause754 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause742 P h v0 v1 v2 v3 hp
  · exact clause741 P h v0 v1 v2 v3 hp

private theorem clause756 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause744 P h v0 v1 v2 hp
  · exact clause743 P h v0 v1 v2 hp

private theorem clause757 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause750 P h v0 v1 hp v2
  · exact clause747 P h v0 v1 hp v2

private theorem clause758 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause745 P h v0 v1 hp v2
  · exact clause748 P h v0 v1 hp v2

private theorem clause759 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause721 P h v0 v1 hp v2
  · exact clause749 P h v0 v1 hp v2

private theorem clause760 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause746 P h v0 v1 hp v2
  · exact clause751 P h v0 v1 hp v2

private theorem clause761 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause717 P h v0 v1 hp v2
  · exact clause752 P h v0 v1 hp v2

private theorem clause762 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause730 P h v0 v1 hp v2
  · exact clause753 P h v0 v1 hp v2

private theorem clause763 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause724 P h v0 v1 hp v2
  · exact clause754 P h v0 v1 hp v2

private theorem clause764 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause758 P h hp v0 v1
  · exact clause757 P h hp v0 v1

private theorem clause765 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause760 P h hp v0 v1
  · exact clause756 P h hp v0 v1

private theorem clause766 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause761 P h hp v0 v1
  · exact clause759 P h hp v0 v1

private theorem clause767 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause763 P h hp v0 v1
  · exact clause762 P h hp v0 v1

private theorem clause768 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause765 P h hp v0
  · exact clause764 P h hp v0

private theorem clause769 (P : Pattern sevenVertex2) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause767 P h hp v0
  · exact clause766 P h hp v0

private theorem clause770 (P : Pattern sevenVertex2) (h : Satisfies P)  : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause769 P h hp
  · exact clause768 P h hp

theorem seven_vertex_case_2 (P : Pattern sevenVertex2) : ¬ Satisfies P := by
  intro h
  exact clause770 P h
theorem seven_vertex_entry_2 : (instances 7)[2]? =
    some ("dumbbell_3_3_2_rot0", sevenVertex2) := rfl

end Thrackle

#print axioms Thrackle.seven_vertex_case_2
#print axioms Thrackle.seven_vertex_entry_2
