import SevenVertexSupport
namespace Thrackle
def eightVertex4 : Inst := ⟨8, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 3)], [(0, [0, 2, 3]), (3, [3, 4, 8])]⟩
open SevenVertexSupport

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 0 7 8 = false) (v2 : P.lt 0 4 8 = true) : False := by
  have rev0 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 8 7 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 4 5 = false) (v2 : P.lt 1 3 5 = true) : False := by
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 5 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 4 7 = false) (v2 : P.lt 1 3 7 = true) : False := by
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 7 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 7 8 = true) (v2 : P.lt 1 3 8 = false) : False := by
  have rev0 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 3 7 8 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 7 8 = false) (v2 : P.lt 1 3 8 = true) : False := by
  have rev0 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 8 7 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = true) (v2 : P.lt 2 4 6 = false) : False := by
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 4 5 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 6 = true) : False := by
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 6 5 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 8 = false) (v2 : P.lt 2 4 8 = true) : False := by
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 8 5 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause8 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 4 8 = true) : False := by
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 8 6 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause9 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 2 4 8 = true) : False := by
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 8 7 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause10 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 2 6 8 = false) : False := by
  have rev0 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 6 7 8 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause11 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 2 6 8 = true) : False := by
  have rev0 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 8 7 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause12 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 1 7 = true) : False := by
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 5 1 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause13 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 3 1 7 = true) : False := by
  have rev0 := P.not_lt 3 1 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 6 1 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause14 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 3 5 7 = false) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 5 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause15 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 6 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause16 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause17 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause18 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 0 6 = false) : False := by
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 2 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause19 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 1 6 = false) : False := by
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 1 2 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause20 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 4 2 7 = false) : False := by
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause21 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause22 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 1 3 = true) (v2 : P.lt 5 0 3 = false) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 1 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause23 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 5 0 3 = false) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause24 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 5 0 3 = true) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause25 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 5 3 8 = true) (v2 : P.lt 5 2 8 = false) : False := by
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 2 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 2 3 8 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause26 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 2 8 = true) : False := by
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 2 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 8 3 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause27 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 7 = true) (v1 : P.lt 5 7 8 = true) (v2 : P.lt 5 2 8 = false) : False := by
  have rev0 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 2 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 2 7 8 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause28 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 5 7 8 = true) (v2 : P.lt 5 3 8 = false) : False := by
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 3 7 8 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause29 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 6 2 4 = false) : False := by
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 2 3 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause30 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 3 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 6 2 4 = true) : False := by
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 4 3 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause31 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 4 8 = false) (v2 : P.lt 6 2 8 = true) : False := by
  have rev0 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 8 4 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause32 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 6 4 8 = false) (v2 : P.lt 6 3 8 = true) : False := by
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 8 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause33 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause34 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause35 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 3 = false) (v2 : P.lt 7 0 3 = true) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause36 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 7 0 3 = true) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause37 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 7 1 3 = false) : False := by
  have rev0 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 1 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause38 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 2 4 = false) : False := by
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 2 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 2 3 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause39 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 2 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.lt 7 2 5 = false) : False := by
  have rev0 := P.not_lt 7 2 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 2 4 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause40 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.lt 7 3 5 = false) : False := by
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 4 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause41 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 1 2 = true) (v2 : P.lt 8 0 2 = false) : False := by
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 8 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause42 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 1 2 = false) (v2 : P.lt 8 0 2 = true) : False := by
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 8 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause43 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 2 5 = true) (v1 : P.lt 8 5 6 = true) (v2 : P.lt 8 2 6 = false) : False := by
  have rev0 := P.not_lt 8 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 8 2 5 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause44 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.sgn 0 4 = -1) (v2 : P.lt 0 4 8 = false) : False := by
  have h248 := h.k1 0 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.not_lt 0 4 8 (by decide) (by decide) (by decide)
  have equation := h248
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause45 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  have h249 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h249
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause46 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  have h249 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h249
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause47 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 8 = -1) : False := by
  have h250 := k2Parity P 0 2 3 1 2 3 8 <|
    h.k2 0 (by decide) 2 3 1 2 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 8 (by decide)
  have equation := h250
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause48 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 0 8 = -1) : False := by
  have h250 := k2Parity P 0 2 3 1 2 3 8 <|
    h.k2 0 (by decide) 2 3 1 2 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 8 (by decide)
  have equation := h250
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause49 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  have h252 := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause50 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) : False := by
  have h252 := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause51 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) : False := by
  have h252 := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause52 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have h255 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h255
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause53 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have h255 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := h255
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause54 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) : False := by
  have h256 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := h256
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause55 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.lt 0 4 5 = false) (v6 : P.sgn 0 6 = -1) : False := by
  have h257 := k2Parity P 0 3 5 3 4 5 6 <|
    h.k2 0 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have equation := h257
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause56 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.lt 0 7 8 = true) : False := by
  have h263 := k2Parity P 0 3 7 3 8 7 8 <|
    h.k2 0 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 8 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.not_lt 0 7 8 (by decide) (by decide) (by decide)
  have equation := h263
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause57 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 0 7 = -1) : False := by
  have h263 := k2Parity P 0 3 7 3 8 7 8 <|
    h.k2 0 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 8 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have equation := h263
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause58 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 1 3 = -1) : False := by
  have h274 := h.k1 1 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 3 (by decide)
  have equation := h274
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0] at equation

private theorem clause59 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = 1) : False := by
  have h276 := k2Parity P 1 0 3 0 2 3 4 <|
    h.k2 1 (by decide) 0 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have equation := h276
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause60 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 1 2 = false) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 8 = -1) : False := by
  have h277 := k2Parity P 1 0 3 0 2 3 8 <|
    h.k2 1 (by decide) 0 3 0 2 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 8 (by decide)
  have equation := h277
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause61 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 5 = -1) : False := by
  have h279 := k2Parity P 1 0 4 0 2 4 5 <|
    h.k2 1 (by decide) 0 4 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.sgn_anti 1 5 (by decide)
  have equation := h279
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause62 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 1 7 = 1) (v5 : P.sgn 1 8 = 1) : False := by
  have h282 := k2Parity P 1 0 7 0 2 7 8 <|
    h.k2 1 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.sgn_anti 1 8 (by decide)
  have equation := h282
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause63 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 5 1 3 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.lt 1 3 4 = false) (v7 : P.sgn 1 5 = 1) (v8 : P.lt 1 3 5 = false) : False := by
  have h293 := k2Parity P 1 0 4 2 3 4 5 <|
    h.k2 1 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 1 4 (by decide)
  have rev6 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 1 5 (by decide)
  have rev8 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have equation := h293
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause64 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 1 4 = -1) (v5 : P.lt 1 3 4 = true) (v6 : P.sgn 1 5 = 1) (v7 : P.lt 1 3 5 = false) : False := by
  have h293 := k2Parity P 1 0 4 2 3 4 5 <|
    h.k2 1 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 5 (by decide)
  have rev7 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have equation := h293
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause65 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 8 1 2 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.lt 1 3 7 = false) (v7 : P.sgn 1 8 = 1) (v8 : P.lt 1 3 8 = false) : False := by
  have h296 := k2Parity P 1 0 7 2 3 7 8 <|
    h.k2 1 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 1 8 (by decide)
  have rev8 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have equation := h296
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause66 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 8 1 2 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.lt 1 3 7 = true) (v7 : P.sgn 1 8 = 1) (v8 : P.lt 1 3 8 = true) : False := by
  have h296 := k2Parity P 1 0 7 2 3 7 8 <|
    h.k2 1 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 1 8 (by decide)
  have rev8 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have equation := h296
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause67 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 8 1 2 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 1 7 = -1) (v5 : P.lt 1 3 7 = true) (v6 : P.sgn 1 8 = 1) (v7 : P.lt 1 3 8 = false) : False := by
  have h296 := k2Parity P 1 0 7 2 3 7 8 <|
    h.k2 1 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 8 (by decide)
  have rev7 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have equation := h296
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause68 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 5 1 3 = false) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 1 3 4 = false) (v5 : P.sgn 1 5 = 1) : False := by
  have h297 := k2Parity P 1 3 4 3 4 4 5 <|
    h.k2 1 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have rev4 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 5 (by decide)
  have equation := h297
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause69 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 5 1 3 = false) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 1 3 4 = true) (v5 : P.sgn 1 5 = 1) : False := by
  have h297 := k2Parity P 1 3 4 3 4 4 5 <|
    h.k2 1 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have rev4 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 5 (by decide)
  have equation := h297
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause70 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 8 = 1) (v4 : P.lt 1 3 8 = false) (v5 : P.sgn 1 7 = -1) : False := by
  have h304 := k2Parity P 1 3 7 3 8 7 8 <|
    h.k2 1 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 8 (by decide)
  have rev4 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have equation := h304
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause71 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 8 = 1) (v4 : P.lt 1 3 8 = true) (v5 : P.sgn 1 7 = -1) : False := by
  have h304 := k2Parity P 1 3 7 3 8 7 8 <|
    h.k2 1 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 8 (by decide)
  have rev4 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have equation := h304
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause72 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 2 8 = -1) (v1 : P.sgn 2 4 = -1) : False := by
  have h315 := h.k1 2 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 8 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have equation := h315
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1] at equation

private theorem clause73 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 2 4 8 = false) : False := by
  have h315 := h.k1 2 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 8 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have equation := h315
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause74 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  have h316 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h316
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause75 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 2 4 = 1) : False := by
  have h316 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h316
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause76 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 8 1 2 = false) (v2 : P.sgn 2 8 = -1) : False := by
  have h317 := k2Parity P 2 1 3 0 1 3 8 <|
    h.k2 2 (by decide) 1 3 0 1 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 8 (by decide)
  have equation := h317
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause77 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 8 1 2 = true) (v2 : P.sgn 2 8 = -1) : False := by
  have h317 := k2Parity P 2 1 3 0 1 3 8 <|
    h.k2 2 (by decide) 1 3 0 1 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 8 (by decide)
  have equation := h317
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause78 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  have h319 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h319
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause79 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h319 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h319
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause80 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  have h319 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h319
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause81 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  have h319 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h319
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause82 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  have h319 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h319
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause83 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  have h319 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h319
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause84 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h320 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h320
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause85 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h320 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h320
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause86 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h320 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h320
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause87 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h320 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h320
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause88 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h320 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h320
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause89 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h320 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h320
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause90 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h320 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h320
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause91 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h320 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h320
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause92 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause93 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause94 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause95 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause96 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause97 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause98 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause99 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause100 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause101 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause102 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause103 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h321 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h321
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause104 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  have h322 := k2Parity P 2 1 7 0 1 7 8 <|
    h.k2 2 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h322
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause105 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  have h322 := k2Parity P 2 1 7 0 1 7 8 <|
    h.k2 2 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h322
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause106 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  have h322 := k2Parity P 2 1 7 0 1 7 8 <|
    h.k2 2 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h322
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause107 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  have h322 := k2Parity P 2 1 7 0 1 7 8 <|
    h.k2 2 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h322
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause108 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  have h322 := k2Parity P 2 1 7 0 1 7 8 <|
    h.k2 2 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h322
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause109 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  have h322 := k2Parity P 2 1 7 0 1 7 8 <|
    h.k2 2 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := h322
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause110 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) : False := by
  have h323 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have equation := h323
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause111 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 2 4 5 = false) : False := by
  have h323 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have equation := h323
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause112 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 2 4 5 = true) : False := by
  have h323 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have equation := h323
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause113 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 2 4 5 = true) : False := by
  have h323 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have equation := h323
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause114 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.lt 2 4 6 = true) : False := by
  have h324 := k2Parity P 2 3 5 3 4 5 6 <|
    h.k2 2 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have rev7 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have equation := h324
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause115 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.lt 2 4 5 = false) (v7 : P.sgn 2 6 = -1) (v8 : P.lt 2 4 6 = false) : False := by
  have h324 := k2Parity P 2 3 5 3 4 5 6 <|
    h.k2 2 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have rev6 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 6 (by decide)
  have rev8 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have equation := h324
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause116 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.lt 2 4 5 = true) (v7 : P.sgn 2 6 = 1) (v8 : P.lt 2 4 6 = true) : False := by
  have h324 := k2Parity P 2 3 5 3 4 5 6 <|
    h.k2 2 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have rev6 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 6 (by decide)
  have rev8 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have equation := h324
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause117 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.lt 2 4 5 = true) (v6 : P.sgn 2 6 = 1) : False := by
  have h324 := k2Parity P 2 3 5 3 4 5 6 <|
    h.k2 2 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have equation := h324
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause118 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.lt 2 4 5 = true) (v6 : P.sgn 2 6 = -1) : False := by
  have h324 := k2Parity P 2 3 5 3 4 5 6 <|
    h.k2 2 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have equation := h324
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause119 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.lt 2 4 5 = false) (v7 : P.sgn 2 6 = 1) : False := by
  have h324 := k2Parity P 2 3 5 3 4 5 6 <|
    h.k2 2 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have rev6 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 6 (by decide)
  have equation := h324
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause120 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.lt 2 4 5 = false) (v6 : P.sgn 2 6 = 1) : False := by
  have h324 := k2Parity P 2 3 5 3 4 5 6 <|
    h.k2 2 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have equation := h324
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause121 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 8 2 5 = false) (v3 : P.lt 8 2 6 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.lt 2 5 8 = true) (v8 : P.sgn 2 6 = 1) : False := by
  have h328 := k2Parity P 2 3 5 3 8 5 6 <|
    h.k2 2 (by decide) 3 5 3 8 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have rev6 := P.sgn_anti 2 5 (by decide)
  have rev7 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 2 6 (by decide)
  have equation := h328
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8] at equation

private theorem clause122 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 8 2 5 = true) (v3 : P.lt 5 2 8 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.lt 6 2 8 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.lt 2 5 8 = true) (v9 : P.sgn 2 6 = 1) : False := by
  have h328 := k2Parity P 2 3 5 3 8 5 6 <|
    h.k2 2 (by decide) 3 5 3 8 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 8 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 8 (by decide)
  have rev7 := P.sgn_anti 2 5 (by decide)
  have rev8 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 2 6 (by decide)
  have equation := h328
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9] at equation

private theorem clause123 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 3 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 8 2 6 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 2 6 8 = false) (v7 : P.sgn 2 7 = -1) (v8 : P.lt 2 7 8 = false) : False := by
  have h329 := k2Parity P 2 3 6 3 8 6 7 <|
    h.k2 2 (by decide) 3 6 3 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 7 (by decide)
  have rev8 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have equation := h329
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause124 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 8 2 6 = true) (v3 : P.lt 6 2 8 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.lt 2 7 8 = true) : False := by
  have h329 := k2Parity P 2 3 6 3 8 6 7 <|
    h.k2 2 (by decide) 3 6 3 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.sgn_anti 2 7 (by decide)
  have rev7 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have equation := h329
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause125 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 8 2 6 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h329 := k2Parity P 2 3 6 3 8 6 7 <|
    h.k2 2 (by decide) 3 6 3 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h329
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause126 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  have h329 := k2Parity P 2 3 6 3 8 6 7 <|
    h.k2 2 (by decide) 3 6 3 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.sgn_anti 2 7 (by decide)
  have equation := h329
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause127 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 8 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 7 8 = false) : False := by
  have h330 := k2Parity P 2 3 7 3 8 7 8 <|
    h.k2 2 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have equation := h330
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause128 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 7 8 = false) : False := by
  have h330 := k2Parity P 2 3 7 3 8 7 8 <|
    h.k2 2 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have equation := h330
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause129 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  have h330 := k2Parity P 2 3 7 3 8 7 8 <|
    h.k2 2 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h330
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause130 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 7 8 = true) : False := by
  have h330 := k2Parity P 2 3 7 3 8 7 8 <|
    h.k2 2 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have equation := h330
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause131 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 8 2 5 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 8 = 1) (v6 : P.lt 2 4 8 = true) (v7 : P.sgn 2 5 = 1) (v8 : P.lt 2 4 5 = true) (v9 : P.lt 2 5 8 = false) (v10 : P.sgn 2 6 = 1) : False := by
  have h332 := k2Parity P 2 3 5 4 8 5 6 <|
    h.k2 2 (by decide) 3 5 4 8 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have rev6 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 5 (by decide)
  have rev8 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev9 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev10 := P.sgn_anti 2 6 (by decide)
  have equation := h332
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8, ← rev9, v9, rev10, v10] at equation

private theorem clause132 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = false) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 8 = 1) (v6 : P.lt 2 4 8 = true) (v7 : P.sgn 2 6 = 1) (v8 : P.lt 2 4 6 = false) (v9 : P.sgn 2 7 = -1) (v10 : P.lt 2 4 7 = true) (v11 : P.lt 2 7 8 = false) : False := by
  have h333 := k2Parity P 2 3 6 4 8 6 7 <|
    h.k2 2 (by decide) 3 6 4 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have rev6 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 6 (by decide)
  have rev8 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 2 7 (by decide)
  have rev10 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev11 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have equation := h333
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8, rev9, v9, ← rev10, v10, ← rev11, v11] at equation

private theorem clause133 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 7 = false) (v1 : P.lt 7 2 4 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 8 = 1) (v4 : P.lt 2 4 8 = true) (v5 : P.sgn 2 7 = -1) : False := by
  have h334 := k2Parity P 2 3 7 4 8 7 8 <|
    h.k2 2 (by decide) 3 7 4 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h334
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause134 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 7 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 2 4 8 = false) : False := by
  have h334 := k2Parity P 2 3 7 4 8 7 8 <|
    h.k2 2 (by decide) 3 7 4 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 8 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have equation := h334
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause135 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 2 4 5 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 5 6 = false) : False := by
  have h335 := k2Parity P 2 4 5 4 5 5 6 <|
    h.k2 2 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have equation := h335
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause136 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 2 4 5 = true) (v5 : P.sgn 2 6 = 1) : False := by
  have h335 := k2Parity P 2 4 5 4 5 5 6 <|
    h.k2 2 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h335
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause137 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 7 2 4 = true) (v4 : P.lt 5 2 7 = false) (v5 : P.lt 7 2 5 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.lt 2 4 6 = true) (v10 : P.sgn 2 7 = -1) (v11 : P.lt 2 4 7 = true) : False := by
  have h336 := k2Parity P 2 4 6 4 5 6 7 <|
    h.k2 2 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.sgn_anti 2 5 (by decide)
  have rev8 := P.sgn_anti 2 6 (by decide)
  have rev9 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev10 := P.sgn_anti 2 7 (by decide)
  have rev11 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h336
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, rev8, v8, ← rev9, v9, rev10, v10, ← rev11, v11] at equation

private theorem clause138 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 8 = false) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 6 7 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.lt 2 6 8 = true) : False := by
  have h340 := k2Parity P 2 6 7 6 7 7 8 <|
    h.k2 2 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have equation := h340
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause139 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 8 = true) (v1 : P.lt 8 2 6 = false) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 2 6 7 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.lt 2 6 8 = false) : False := by
  have h340 := k2Parity P 2 6 7 6 7 7 8 <|
    h.k2 2 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have rev6 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have equation := h340
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause140 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 5 = false) (v3 : P.lt 5 1 3 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  have h342 := k2Parity P 3 1 4 0 1 4 5 <|
    h.k2 3 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h342
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause141 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 5 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  have h342 := k2Parity P 3 1 4 0 1 4 5 <|
    h.k2 3 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have equation := h342
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause142 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 1 3 5 = false) (v3 : P.lt 5 1 3 = true) (v4 : P.lt 1 3 6 = true) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  have h343 := k2Parity P 3 1 5 0 1 5 6 <|
    h.k2 3 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 3 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have equation := h343
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7] at equation

private theorem clause143 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 7 1 3 = false) (v3 : P.lt 1 3 8 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 1 7 = false) : False := by
  have h345 := k2Parity P 3 1 7 0 1 7 8 <|
    h.k2 3 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := h345
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause144 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 1 3 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.lt 3 1 5 = true) (v7 : P.sgn 3 6 = 1) (v8 : P.lt 3 1 6 = true) : False := by
  have h347 := k2Parity P 3 2 5 1 2 5 6 <|
    h.k2 3 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 1 6 (by decide) (by decide) (by decide)
  have equation := h347
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause145 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 1 3 6 = true) (v2 : P.lt 6 1 3 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 3 = true) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.lt 3 1 5 = true) (v8 : P.sgn 3 6 = 1) (v9 : P.lt 3 1 6 = true) : False := by
  have h347 := k2Parity P 3 2 5 1 2 5 6 <|
    h.k2 3 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 3 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 3 6 (by decide)
  have rev9 := P.not_lt 3 1 6 (by decide) (by decide) (by decide)
  have equation := h347
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9] at equation

private theorem clause146 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.lt 1 3 8 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  have h349 := k2Parity P 3 2 7 1 2 7 8 <|
    h.k2 3 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h349
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause147 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  have h350 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h350
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause148 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  have h350 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h350
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause149 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = false) : False := by
  have h350 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have equation := h350
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause150 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = true) : False := by
  have h350 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have equation := h350
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause151 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 3 5 6 = false) (v7 : P.sgn 3 7 = -1) : False := by
  have h351 := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 7 (by decide)
  have equation := h351
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause152 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.lt 3 5 6 = false) (v6 : P.sgn 3 7 = -1) : False := by
  have h351 := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := h351
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause153 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = false) (v4 : P.sgn 3 7 = -1) (v5 : P.lt 3 6 7 = true) : False := by
  have h353 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h353
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause154 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 5 7 = true) : False := by
  have h353 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h353
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause155 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 8 = true) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 3 6 7 = false) : False := by
  have h355 := k2Parity P 3 6 7 6 7 7 8 <|
    h.k2 3 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h355
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause156 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 8 = true) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 3 6 7 = true) : False := by
  have h355 := k2Parity P 3 6 7 6 7 7 8 <|
    h.k2 3 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h355
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause157 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 8 = true) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 3 6 7 = false) : False := by
  have h355 := k2Parity P 3 6 7 6 7 7 8 <|
    h.k2 3 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h355
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause158 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = -1) : False := by
  have h356 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have equation := h356
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1] at equation

private theorem clause159 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 0 2 = true) : False := by
  have h356 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h356
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause160 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 4 0 2 = false) : False := by
  have h356 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h356
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause161 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 4 8 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 7 = 1) : False := by
  have h366 := k2Parity P 4 0 7 0 3 7 8 <|
    h.k2 4 (by decide) 0 7 0 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have equation := h366
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause162 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 4 = -1) : False := by
  have h367 := k2Parity P 4 0 1 2 3 0 1 <|
    h.k2 4 (by decide) 0 1 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have equation := h367
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause163 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 1 4 = -1) : False := by
  have h368 := k2Parity P 4 0 2 2 3 1 2 <|
    h.k2 4 (by decide) 0 2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 1 4 (by decide)
  have equation := h368
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause164 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 4 6 = -1) : False := by
  have h369 := k2Parity P 4 0 5 2 3 5 6 <|
    h.k2 4 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have equation := h369
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause165 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  have h369 := k2Parity P 4 0 5 2 3 5 6 <|
    h.k2 4 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have equation := h369
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause166 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 4 6 = -1) : False := by
  have h369 := k2Parity P 4 0 5 2 3 5 6 <|
    h.k2 4 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have equation := h369
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause167 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 4 2 6 = false) : False := by
  have h369 := k2Parity P 4 0 5 2 3 5 6 <|
    h.k2 4 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := h369
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause168 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 4 6 = -1) (v7 : P.lt 4 2 6 = true) (v8 : P.sgn 4 7 = 1) (v9 : P.lt 4 2 7 = true) : False := by
  have h370 := k2Parity P 4 0 6 2 3 6 7 <|
    h.k2 4 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 4 (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have rev7 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 4 7 (by decide)
  have rev9 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have equation := h370
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9] at equation

private theorem clause169 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 4 8 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 4 7 = 1) : False := by
  have h371 := k2Parity P 4 0 7 2 3 7 8 <|
    h.k2 4 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have equation := h371
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause170 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 7 2 4 = false) (v2 : P.lt 2 4 8 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 4 7 = 1) (v6 : P.lt 4 2 7 = false) : False := by
  have h371 := k2Parity P 4 0 7 2 3 7 8 <|
    h.k2 4 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have equation := h371
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause171 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 7 2 4 = false) (v2 : P.lt 2 4 8 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 4 7 = 1) : False := by
  have h371 := k2Parity P 4 0 7 2 3 7 8 <|
    h.k2 4 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have equation := h371
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause172 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 5 = true) (v1 : P.lt 1 4 6 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 4 6 = -1) (v7 : P.lt 4 1 6 = true) : False := by
  have h376 := k2Parity P 4 2 5 1 2 5 6 <|
    h.k2 4 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.sgn_anti 2 4 (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have rev7 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have equation := h376
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause173 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 5 = true) (v1 : P.lt 1 4 6 = true) (v2 : P.lt 6 1 4 = false) (v3 : P.lt 2 4 5 = true) (v4 : P.lt 2 4 6 = true) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 4 6 = -1) (v8 : P.lt 4 1 6 = true) : False := by
  have h376 := k2Parity P 4 2 5 1 2 5 6 <|
    h.k2 4 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 4 (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have rev8 := P.not_lt 4 1 6 (by decide) (by decide) (by decide)
  have equation := h376
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause174 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 6 = true) (v1 : P.lt 6 1 4 = true) (v2 : P.lt 1 4 7 = true) (v3 : P.lt 7 1 4 = true) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 2 4 7 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 4 6 = -1) (v9 : P.lt 4 2 6 = true) (v10 : P.sgn 4 7 = 1) (v11 : P.lt 4 2 7 = true) : False := by
  have h377 := k2Parity P 4 2 6 1 2 6 7 <|
    h.k2 4 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 4 (by decide)
  have rev7 := P.sgn_anti 2 4 (by decide)
  have rev8 := P.sgn_anti 4 6 (by decide)
  have rev9 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev10 := P.sgn_anti 4 7 (by decide)
  have rev11 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have equation := h377
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, rev8, v8, ← rev9, v9, rev10, v10, ← rev11, v11] at equation

private theorem clause175 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 4 6 7 = true) : False := by
  have h379 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := h379
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause176 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.lt 6 4 8 = false) (v2 : P.sgn 4 6 = -1) (v3 : P.sgn 4 7 = 1) (v4 : P.lt 4 6 7 = false) : False := by
  have h380 := k2Parity P 4 5 7 5 6 7 8 <|
    h.k2 4 (by decide) 5 7 5 6 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := h380
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause177 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.lt 6 4 8 = false) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 4 7 = 1) : False := by
  have h380 := k2Parity P 4 5 7 5 6 7 8 <|
    h.k2 4 (by decide) 5 7 5 6 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have equation := h380
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause178 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.lt 6 4 8 = true) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.lt 4 6 7 = true) : False := by
  have h380 := k2Parity P 4 5 7 5 6 7 8 <|
    h.k2 4 (by decide) 5 7 5 6 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := h380
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause179 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 4 8 = true) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = 1) (v3 : P.lt 4 6 7 = false) : False := by
  have h381 := k2Parity P 4 6 7 6 7 7 8 <|
    h.k2 4 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := h381
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause180 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 4 8 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.lt 4 6 7 = false) : False := by
  have h381 := k2Parity P 4 6 7 6 7 7 8 <|
    h.k2 4 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := h381
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause181 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = true) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause182 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 5 2 3 = false) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause183 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 0 2 = true) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause184 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 5 0 2 = false) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause185 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause186 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = false) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause187 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause188 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = false) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause189 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = 1) : False := by
  have h382 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have equation := h382
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause190 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 5 = -1) (v1 : P.sgn 5 8 = -1) : False := by
  have h383 := h.k1 5 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 5 (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have equation := h383
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1] at equation

private theorem clause191 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 5 = -1) (v1 : P.sgn 5 8 = 1) (v2 : P.lt 5 3 8 = true) : False := by
  have h383 := h.k1 5 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 5 (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have rev2 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have equation := h383
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause192 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 5 = 1) (v1 : P.sgn 5 8 = -1) (v2 : P.lt 5 3 8 = false) : False := by
  have h383 := h.k1 5 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 5 (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have rev2 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have equation := h383
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause193 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 2 4 5 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = true) (v5 : P.sgn 3 5 = 1) : False := by
  have h386 := k2Parity P 5 0 3 0 2 3 4 <|
    h.k2 5 (by decide) 0 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h386
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause194 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.lt 5 0 3 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.lt 5 1 3 = true) : False := by
  have h391 := k2Parity P 5 0 1 0 3 0 1 <|
    h.k2 5 (by decide) 0 1 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 5 (by decide)
  have rev6 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have equation := h391
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause195 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 0 3 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 3 = true) (v7 : P.sgn 2 5 = 1) : False := by
  have h392 := k2Parity P 5 0 2 0 3 1 2 <|
    h.k2 5 (by decide) 0 2 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 5 (by decide)
  have rev5 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 5 (by decide)
  have equation := h392
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause196 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 0 3 = true) : False := by
  have h393 := k2Parity P 5 0 3 0 3 3 4 <|
    h.k2 5 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := h393
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause197 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 1 5 = 1) : False := by
  have h398 := k2Parity P 5 0 1 2 3 0 1 <|
    h.k2 5 (by decide) 0 1 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have rev6 := P.sgn_anti 1 5 (by decide)
  have equation := h398
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause198 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 1 5 = 1) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = true) : False := by
  have h399 := k2Parity P 5 0 2 2 3 1 2 <|
    h.k2 5 (by decide) 0 2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 1 5 (by decide)
  have rev4 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h399
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause199 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 2 3 = false) : False := by
  have h400 := k2Parity P 5 0 3 2 3 3 4 <|
    h.k2 5 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h400
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause200 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
  have h400 := k2Parity P 5 0 3 2 3 3 4 <|
    h.k2 5 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h400
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause201 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 2 3 = true) : False := by
  have h400 := k2Parity P 5 0 3 2 3 3 4 <|
    h.k2 5 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h400
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause202 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
  have h400 := k2Parity P 5 0 3 2 3 3 4 <|
    h.k2 5 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h400
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause203 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 5 8 = true) (v1 : P.lt 8 2 5 = false) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 5 8 = 1) : False := by
  have h401 := k2Parity P 5 0 3 2 3 3 8 <|
    h.k2 5 (by decide) 0 3 2 3 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 2 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 8 (by decide)
  have equation := h401
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause204 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 5 8 = true) (v1 : P.lt 8 2 5 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 5 8 = 1) (v6 : P.lt 5 3 8 = false) : False := by
  have h401 := k2Parity P 5 0 3 2 3 3 8 <|
    h.k2 5 (by decide) 0 3 2 3 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 2 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 8 (by decide)
  have rev6 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have equation := h401
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause205 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 1 4 5 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.lt 5 0 3 = false) : False := by
  have h406 := k2Parity P 5 1 3 0 1 3 4 <|
    h.k2 5 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 1 5 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := h406
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause206 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 1 4 5 = false) (v3 : P.lt 2 4 5 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.lt 5 2 3 = true) : False := by
  have h411 := k2Parity P 5 2 3 1 2 3 4 <|
    h.k2 5 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 5 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h411
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause207 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 5 7 = -1) (v6 : P.lt 5 3 7 = false) : False := by
  have h416 := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := h416
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause208 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 5 7 = -1) (v5 : P.sgn 5 8 = 1) : False := by
  have h417 := k2Parity P 5 3 7 3 4 7 8 <|
    h.k2 5 (by decide) 3 7 3 4 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.sgn_anti 5 8 (by decide)
  have equation := h417
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause209 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 8 5 6 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 5 8 = 1) (v5 : P.lt 5 3 8 = false) (v6 : P.sgn 5 7 = -1) (v7 : P.lt 5 3 7 = false) (v8 : P.lt 5 7 8 = true) : False := by
  have h418 := k2Parity P 5 3 6 3 8 6 7 <|
    h.k2 5 (by decide) 3 6 3 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 5 8 (by decide)
  have rev5 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev8 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h418
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7, ← rev8, v8] at equation

private theorem clause210 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.lt 8 5 6 = false) (v2 : P.sgn 5 8 = -1) (v3 : P.sgn 5 7 = -1) : False := by
  have h420 := k2Parity P 5 3 6 4 8 6 7 <|
    h.k2 5 (by decide) 3 6 4 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have equation := h420
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause211 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.lt 8 5 6 = false) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  have h420 := k2Parity P 5 3 6 4 8 6 7 <|
    h.k2 5 (by decide) 3 6 4 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have equation := h420
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause212 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.lt 8 5 6 = true) (v2 : P.sgn 5 8 = -1) (v3 : P.sgn 5 7 = -1) : False := by
  have h420 := k2Parity P 5 3 6 4 8 6 7 <|
    h.k2 5 (by decide) 3 6 4 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have equation := h420
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause213 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.lt 8 5 6 = true) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = -1) (v4 : P.lt 5 7 8 = false) : False := by
  have h420 := k2Parity P 5 3 6 4 8 6 7 <|
    h.k2 5 (by decide) 3 6 4 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have rev4 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h420
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause214 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.lt 8 5 6 = true) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  have h420 := k2Parity P 5 3 6 4 8 6 7 <|
    h.k2 5 (by decide) 3 6 4 8 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have equation := h420
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause215 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 5 8 = -1) (v2 : P.sgn 5 7 = 1) : False := by
  have h421 := k2Parity P 5 3 7 4 8 7 8 <|
    h.k2 5 (by decide) 3 7 4 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have equation := h421
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause216 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 5 7 = -1) : False := by
  have h421 := k2Parity P 5 3 7 4 8 7 8 <|
    h.k2 5 (by decide) 3 7 4 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have equation := h421
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause217 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 7 8 = false) : False := by
  have h421 := k2Parity P 5 3 7 4 8 7 8 <|
    h.k2 5 (by decide) 3 7 4 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h421
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause218 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 5 8 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 7 8 = true) : False := by
  have h421 := k2Parity P 5 3 7 4 8 7 8 <|
    h.k2 5 (by decide) 3 7 4 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h421
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause219 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 7 8 = true) : False := by
  have h421 := k2Parity P 5 3 7 4 8 7 8 <|
    h.k2 5 (by decide) 3 7 4 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h421
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause220 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 5 6 = false) (v1 : P.sgn 5 7 = -1) (v2 : P.sgn 5 8 = -1) (v3 : P.lt 5 7 8 = false) : False := by
  have h422 := k2Parity P 5 6 7 6 7 7 8 <|
    h.k2 5 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h422
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause221 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 5 6 = false) (v1 : P.sgn 5 7 = -1) (v2 : P.sgn 5 8 = 1) : False := by
  have h422 := k2Parity P 5 6 7 6 7 7 8 <|
    h.k2 5 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have equation := h422
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause222 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 5 6 = false) (v1 : P.sgn 5 7 = 1) (v2 : P.sgn 5 8 = -1) : False := by
  have h422 := k2Parity P 5 6 7 6 7 7 8 <|
    h.k2 5 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have equation := h422
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause223 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 5 6 = false) (v1 : P.sgn 5 7 = 1) (v2 : P.sgn 5 8 = 1) (v3 : P.lt 5 7 8 = false) : False := by
  have h422 := k2Parity P 5 6 7 6 7 7 8 <|
    h.k2 5 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h422
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause224 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 5 6 = true) (v1 : P.sgn 5 7 = -1) (v2 : P.sgn 5 8 = -1) (v3 : P.lt 5 7 8 = true) : False := by
  have h422 := k2Parity P 5 6 7 6 7 7 8 <|
    h.k2 5 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h422
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause225 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 5 6 = true) (v1 : P.sgn 5 7 = 1) (v2 : P.sgn 5 8 = 1) (v3 : P.lt 5 7 8 = true) : False := by
  have h422 := k2Parity P 5 6 7 6 7 7 8 <|
    h.k2 5 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have equation := h422
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause226 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 6 = 1) (v1 : P.sgn 6 8 = -1) (v2 : P.lt 6 3 8 = false) (v3 : P.sgn 4 6 = -1) (v4 : P.lt 6 3 4 = true) : False := by
  have h424 := h.k1 6 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 6 (by decide)
  have rev1 := P.sgn_anti 6 8 (by decide)
  have rev2 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 4 6 (by decide)
  have rev4 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h424
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause227 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 6 = 1) (v1 : P.sgn 6 8 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 6 4 8 = false) : False := by
  have h424 := h.k1 6 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 6 (by decide)
  have rev1 := P.sgn_anti 6 8 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have equation := h424
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause228 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 6 = true) (v1 : P.lt 1 3 6 = true) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 1 6 = -1) : False := by
  have h432 := k2Parity P 6 0 1 0 3 0 1 <|
    h.k2 6 (by decide) 0 1 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h432
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause229 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 6 2 3 = true) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 6 2 4 = false) : False := by
  have h441 := k2Parity P 6 0 3 2 3 3 4 <|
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
  have equation := h441
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause230 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 4 6 = -1) : False := by
  have h441 := k2Parity P 6 0 3 2 3 3 4 <|
    h.k2 6 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have equation := h441
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause231 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 6 2 3 = true) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 6 2 4 = true) : False := by
  have h441 := k2Parity P 6 0 3 2 3 3 4 <|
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
  have equation := h441
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause232 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 6 2 3 = false) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 6 2 4 = true) : False := by
  have h441 := k2Parity P 6 0 3 2 3 3 4 <|
    h.k2 6 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := h441
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause233 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 6 2 3 = true) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 6 2 4 = false) : False := by
  have h441 := k2Parity P 6 0 3 2 3 3 4 <|
    h.k2 6 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := h441
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause234 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 8 2 6 = false) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 6 2 3 = true) (v5 : P.sgn 6 8 = -1) : False := by
  have h442 := k2Parity P 6 0 3 2 3 3 8 <|
    h.k2 6 (by decide) 0 3 2 3 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 6 8 (by decide)
  have equation := h442
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause235 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 8 2 6 = false) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 6 8 = -1) (v6 : P.lt 6 2 8 = false) : False := by
  have h442 := k2Parity P 6 0 3 2 3 3 8 <|
    h.k2 6 (by decide) 0 3 2 3 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 6 8 (by decide)
  have rev6 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have equation := h442
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause236 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 4 6 = -1) (v8 : P.lt 6 2 4 = false) (v9 : P.lt 6 3 4 = false) : False := by
  have h444 := k2Parity P 6 0 4 2 3 4 5 <|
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
  have equation := h444
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8, ← rev9, v9] at equation

private theorem clause237 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) (v7 : P.lt 6 3 4 = false) : False := by
  have h444 := k2Parity P 6 0 4 2 3 4 5 <|
    h.k2 6 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have rev7 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h444
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause238 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 5 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.lt 6 2 3 = false) (v6 : P.sgn 4 6 = -1) (v7 : P.lt 6 2 4 = false) (v8 : P.lt 6 3 4 = false) : False := by
  have h444 := k2Parity P 6 0 4 2 3 4 5 <|
    h.k2 6 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have rev7 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev8 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h444
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7, ← rev8, v8] at equation

private theorem clause239 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 6 8 = -1) (v8 : P.lt 6 2 8 = false) : False := by
  have h445 := k2Parity P 6 0 7 2 3 7 8 <|
    h.k2 6 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 6 8 (by decide)
  have rev8 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause240 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 6 8 = 1) (v8 : P.lt 6 2 8 = false) (v9 : P.lt 6 3 8 = false) : False := by
  have h445 := k2Parity P 6 0 7 2 3 7 8 <|
    h.k2 6 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 6 8 (by decide)
  have rev8 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev9 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8, ← rev9, v9] at equation

private theorem clause241 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 6 8 = -1) (v7 : P.lt 6 3 8 = true) : False := by
  have h445 := k2Parity P 6 0 7 2 3 7 8 <|
    h.k2 6 (by decide) 0 7 2 3 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 6 8 (by decide)
  have rev7 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause242 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 6 = true) (v1 : P.lt 1 4 6 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.lt 6 1 3 = true) (v8 : P.sgn 4 6 = -1) (v9 : P.lt 6 1 4 = true) : False := by
  have h452 := k2Parity P 6 2 3 1 2 3 4 <|
    h.k2 6 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 4 6 (by decide)
  have rev9 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have equation := h452
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9] at equation

private theorem clause243 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 6 3 4 = true) : False := by
  have h457 := k2Parity P 6 3 4 3 4 4 5 <|
    h.k2 6 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h457
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause244 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 6 3 4 = true) : False := by
  have h457 := k2Parity P 6 3 4 3 4 4 5 <|
    h.k2 6 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h457
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause245 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 4 6 = 1) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 6 8 = 1) : False := by
  have h458 := k2Parity P 6 3 7 3 4 7 8 <|
    h.k2 6 (by decide) 3 7 3 4 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.sgn_anti 4 6 (by decide)
  have rev4 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 6 8 (by decide)
  have equation := h458
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause246 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 6 8 = -1) : False := by
  have h458 := k2Parity P 6 3 7 3 4 7 8 <|
    h.k2 6 (by decide) 3 7 3 4 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.sgn_anti 4 6 (by decide)
  have rev4 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 6 8 (by decide)
  have equation := h458
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause247 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 6 8 = -1) (v3 : P.lt 6 3 8 = false) : False := by
  have h460 := k2Parity P 6 3 7 3 8 7 8 <|
    h.k2 6 (by decide) 3 7 3 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 6 8 (by decide)
  have rev3 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have equation := h460
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause248 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 5 6 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 6 8 = -1) (v3 : P.lt 6 4 8 = false) : False := by
  have h461 := k2Parity P 6 3 4 4 8 4 5 <|
    h.k2 6 (by decide) 3 4 4 8 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 6 8 (by decide)
  have rev3 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have equation := h461
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause249 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) : False := by
  have h464 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h464
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause250 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
  have h464 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h464
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause251 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 7 0 2 = true) : False := by
  have h464 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h464
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause252 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) : False := by
  have h464 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h464
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause253 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = false) : False := by
  have h464 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h464
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause254 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) (v1 : P.sgn 4 7 = -1) : False := by
  have h465 := h.k1 7 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 7 (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have equation := h465
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1] at equation

private theorem clause255 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) (v1 : P.sgn 4 7 = 1) (v2 : P.lt 7 3 4 = false) : False := by
  have h465 := h.k1 7 (by decide) 3 3 4 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 7 (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have equation := h465
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause256 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 7 1 2 = true) : False := by
  have h466 := k2Parity P 7 0 1 0 2 0 1 <|
    h.k2 7 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := h466
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause257 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 1 7 = -1) (v5 : P.lt 7 0 1 = false) : False := by
  have h473 := k2Parity P 7 0 1 0 3 0 1 <|
    h.k2 7 (by decide) 0 1 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have equation := h473
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause258 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.lt 7 0 1 = false) : False := by
  have h473 := k2Parity P 7 0 1 0 3 0 1 <|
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
  have equation := h473
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause259 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 0 7 8 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = 1) (v5 : P.lt 7 3 4 = false) : False := by
  have h477 := k2Parity P 7 0 3 0 3 4 8 <|
    h.k2 7 (by decide) 0 3 0 3 4 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have equation := h477
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause260 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 4 7 = 1) (v5 : P.lt 7 2 4 = false) (v6 : P.lt 7 3 4 = true) : False := by
  have h482 := k2Parity P 7 0 3 2 3 3 4 <|
    h.k2 7 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 2 4 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have equation := h482
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause261 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 4 7 = 1) (v5 : P.lt 7 3 4 = true) : False := by
  have h482 := k2Parity P 7 0 3 2 3 3 4 <|
    h.k2 7 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have equation := h482
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause262 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
  have h483 := k2Parity P 7 0 3 2 3 3 8 <|
    h.k2 7 (by decide) 0 3 2 3 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h483
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause263 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = false) : False := by
  have h483 := k2Parity P 7 0 3 2 3 3 8 <|
    h.k2 7 (by decide) 0 3 2 3 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h483
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause264 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = true) : False := by
  have h483 := k2Parity P 7 0 3 2 3 3 8 <|
    h.k2 7 (by decide) 0 3 2 3 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h483
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause265 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
  have h483 := k2Parity P 7 0 3 2 3 3 8 <|
    h.k2 7 (by decide) 0 3 2 3 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h483
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause266 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 1 7 8 = true) (v3 : P.lt 2 7 8 = false) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 7 2 3 = true) : False := by
  have h494 := k2Parity P 7 2 3 1 2 3 8 <|
    h.k2 7 (by decide) 2 3 1 2 3 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 7 8 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h494
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause267 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 1 7 8 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 4 7 = 1) (v8 : P.lt 7 1 4 = false) : False := by
  have h495 := k2Parity P 7 2 3 1 2 4 8 <|
    h.k2 7 (by decide) 2 3 1 2 4 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.sgn_anti 2 7 (by decide)
  have rev7 := P.sgn_anti 4 7 (by decide)
  have rev8 := P.not_lt 7 1 4 (by decide) (by decide) (by decide)
  have equation := h495
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause268 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 4 5 = false) : False := by
  have h502 := k2Parity P 7 3 4 4 8 4 5 <|
    h.k2 7 (by decide) 3 4 4 8 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have equation := h502
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause269 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = false) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 5 7 = -1) : False := by
  have h502 := k2Parity P 7 3 4 4 8 4 5 <|
    h.k2 7 (by decide) 3 4 4 8 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have equation := h502
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause270 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 4 5 = true) : False := by
  have h502 := k2Parity P 7 3 4 4 8 4 5 <|
    h.k2 7 (by decide) 3 4 4 8 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have equation := h502
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause271 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 6 7 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 4 5 = true) : False := by
  have h504 := k2Parity P 7 4 5 4 5 5 6 <|
    h.k2 7 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have equation := h504
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause272 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 4 5 = true) : False := by
  have h504 := k2Parity P 7 4 5 4 5 5 6 <|
    h.k2 7 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have equation := h504
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause273 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 8 = -1) (v1 : P.sgn 2 8 = 1) (v2 : P.lt 8 0 2 = true) : False := by
  have h505 := h.k1 8 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have equation := h505
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause274 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.sgn 2 8 = -1) (v2 : P.lt 8 0 2 = false) : False := by
  have h505 := h.k1 8 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have equation := h505
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause275 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.sgn 2 8 = 1) : False := by
  have h505 := h.k1 8 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 8 (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have equation := h505
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    rev0, v0, rev1, v1] at equation

private theorem clause276 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 0 8 = -1) (v3 : P.sgn 1 8 = 1) : False := by
  have h516 := k2Parity P 8 0 1 2 3 0 1 <|
    h.k2 8 (by decide) 0 1 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 8 (by decide)
  have rev2 := P.sgn_anti 0 8 (by decide)
  have rev3 := P.sgn_anti 1 8 (by decide)
  have equation := h516
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause277 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 8 = true) (v1 : P.lt 2 5 8 = true) (v2 : P.lt 5 3 8 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 5 8 = -1) (v5 : P.lt 8 2 5 = false) : False := by
  have h518 := k2Parity P 8 0 4 2 3 4 5 <|
    h.k2 8 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.sgn_anti 5 8 (by decide)
  have rev5 := P.not_lt 8 2 5 (by decide) (by decide) (by decide)
  have equation := h518
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause278 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 8 = true) (v1 : P.lt 2 5 8 = true) (v2 : P.lt 5 3 8 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 5 8 = 1) : False := by
  have h518 := k2Parity P 8 0 4 2 3 4 5 <|
    h.k2 8 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.sgn_anti 5 8 (by decide)
  have equation := h518
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause279 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 5 8 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 3 8 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 5 8 = 1) (v7 : P.lt 8 2 5 = false) (v8 : P.sgn 6 8 = -1) (v9 : P.lt 8 2 6 = false) : False := by
  have h519 := k2Parity P 8 0 5 2 3 5 6 <|
    h.k2 8 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 5 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 8 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have rev6 := P.sgn_anti 5 8 (by decide)
  have rev7 := P.not_lt 8 2 5 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 6 8 (by decide)
  have rev9 := P.not_lt 8 2 6 (by decide) (by decide) (by decide)
  have equation := h519
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9] at equation

private theorem clause280 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 8 = false) (v2 : P.lt 2 7 8 = true) (v3 : P.lt 6 3 8 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  have h520 := k2Parity P 8 0 6 2 3 6 7 <|
    h.k2 8 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 6 8 (by decide)
  have equation := h520
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause281 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 6 3 8 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  have h520 := k2Parity P 8 0 6 2 3 6 7 <|
    h.k2 8 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 6 8 (by decide)
  have equation := h520
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause282 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 3 8 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 6 8 = -1) : False := by
  have h520 := k2Parity P 8 0 6 2 3 6 7 <|
    h.k2 8 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 8 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 8 (by decide)
  have rev4 := P.sgn_anti 6 8 (by decide)
  have equation := h520
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause283 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 4 8 = true) (v1 : P.lt 5 7 8 = true) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 6 8 = -1) (v4 : P.lt 8 5 6 = true) : False := by
  have h529 := k2Parity P 8 4 6 4 5 6 7 <|
    h.k2 8 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 4 8 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 5 8 (by decide)
  have rev3 := P.sgn_anti 6 8 (by decide)
  have rev4 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have equation := h529
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause284 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 6 8 = 1) (v3 : P.lt 8 5 6 = true) : False := by
  have h530 := k2Parity P 8 5 6 5 6 6 7 <|
    h.k2 8 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 7 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 5 8 (by decide)
  have rev2 := P.sgn_anti 6 8 (by decide)
  have rev3 := P.not_lt 8 5 6 (by decide) (by decide) (by decide)
  have equation := h530
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex4,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause285 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause18 P h v1 v2 hp
  · exact clause55 P h v3 v4 hp v5 v6 v0 v7

private theorem clause286 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 7 2 4 = true) (v8 : P.lt 7 2 5 = true) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 2 7
  · exact clause137 P h v2 v6 v3 v7 hp v8 v9 v10 v11 v0 v12 v1
  · exact clause27 P h hp v5 v4

private theorem clause287 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 1 4 6 = true) (v2 : P.lt 1 3 6 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 6 = true) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 2 3 = true) (v8 : P.lt 6 1 4 = true) (v9 : P.lt 6 2 3 = true) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 1 6 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause145 P h v0 v2 hp v7 v9 v10 v13 v4 v14 v5
  · exact clause242 P h v2 v1 v3 v6 v11 v12 v14 hp v15 v8

private theorem clause288 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 6 = true) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 7 8 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 2 7 = true) (v8 : P.lt 6 1 4 = true) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 1 4
  · exact clause267 P h v1 v2 v4 v7 v5 v10 v12 v14 hp
  · exact clause174 P h v0 v8 v1 hp v3 v4 v9 v11 v13 v6 v14 v7

private theorem clause289 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 4 6 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 7 8 = false) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 2 4 7 = true) (v6 : P.lt 2 7 8 = false) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 4 2 7 = true) (v9 : P.lt 6 1 4 = true) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause2 P h v0 hp v2
  · exact clause288 P h v1 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause290 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 7 2 4 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause39 P h v7 v8 hp
  · exact clause286 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v9 v10 v11 v12

private theorem clause291 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 3 6 = true) (v2 : P.lt 3 1 6 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 6 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause228 P h v2 v1 hp v10 v6 v9
  · exact clause285 P h v0 v3 v4 v5 v6 v7 v8 hp

private theorem clause292 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 3 6 = true) (v3 : P.lt 3 1 6 = true) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 1 3 = true) (v7 : P.lt 5 0 3 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = -1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 1 6 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause291 P h v0 v2 v3 v4 v5 v7 hp v8 v9 v11 v13
  · exact clause142 P h v7 hp v1 v6 v2 v10 v12 v13

private theorem clause293 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 4 6 = true) (v3 : P.lt 1 3 6 = true) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 3 1 5 = true) (v6 : P.lt 3 1 6 = true) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 1 3 = true) (v10 : P.lt 5 0 3 = true) (v11 : P.lt 5 2 3 = true) (v12 : P.lt 6 1 4 = true) (v13 : P.lt 6 2 3 = true) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 1 3 = 1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 6 = 1) (v20 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause287 P h v1 v2 v3 v4 v5 v6 v8 v11 v12 v13 v16 hp v17 v18 v19 v20
  · exact clause292 P h v0 v1 v3 v6 v7 v8 v9 v10 v14 v15 v16 hp v18 v19

private theorem clause294 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 4 6 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 6 = true) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 3 = true) (v9 : P.lt 5 0 3 = true) (v10 : P.lt 5 2 3 = true) (v11 : P.lt 6 1 4 = true) (v12 : P.lt 6 2 3 = true) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 1 3 = 1) (v16 : P.sgn 2 6 = 1) (v17 : P.sgn 3 5 = -1) (v18 : P.sgn 3 6 = 1) (v19 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 1 3 6
  · exact clause144 P h v1 hp v10 v12 v15 v17 v4 v18 v5
  · exact clause293 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19

private theorem clause295 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 4 6 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 1 3 = true) (v10 : P.lt 5 0 3 = true) (v11 : P.lt 5 2 3 = true) (v12 : P.lt 6 1 4 = true) (v13 : P.lt 6 2 3 = true) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 1 3 = 1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 6 = 1) (v20 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 1 6
  · exact clause13 P h hp v6 v5
  · exact clause294 P h v0 v1 v2 v3 v4 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause296 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 8 = true) (v1 : P.lt 0 7 8 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause0 P h hp v1 v0
  · exact clause161 P h hp v0 v2 v3 v4

private theorem clause297 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 8 = true) (v1 : P.lt 0 7 8 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause259 P h hp v1 v4 v5 v6 v2
  · exact clause161 P h hp v0 v2 v3 v6

private theorem clause298 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 7 8 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 0 4 8
  · exact clause44 P h v2 v3 hp
  · exact clause296 P h hp v0 v1 v3 v4

private theorem clause299 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 7 8 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 0 4 8
  · exact clause44 P h v2 v3 hp
  · exact clause297 P h hp v0 v1 v3 v4 v5 v6

private theorem clause300 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 8 = 1) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 0 7 8
  · exact clause298 P h hp v1 v2 v3 v5
  · exact clause56 P h v0 v2 v4 hp

private theorem clause301 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 8 = 1) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 0 7 8
  · exact clause298 P h hp v0 v1 v2 v5
  · exact clause299 P h hp v0 v1 v2 v3 v4 v5

private theorem clause302 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 5 = true) (v1 : P.lt 1 4 6 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 1 6
  · exact clause19 P h v4 v5 hp
  · exact clause172 P h v0 v1 v2 v3 v6 v7 v8 hp

private theorem clause303 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 5 = true) (v1 : P.lt 1 4 6 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 6 1 4 = false) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 1 6
  · exact clause19 P h v4 v5 hp
  · exact clause173 P h v0 v1 v6 v2 v3 v7 v8 v9 hp

private theorem clause304 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 4 5 = true) (v2 : P.lt 1 4 6 = true) (v3 : P.lt 1 3 7 = true) (v4 : P.lt 1 7 8 = false) (v5 : P.lt 2 4 5 = true) (v6 : P.lt 2 4 6 = true) (v7 : P.lt 2 4 7 = true) (v8 : P.lt 2 7 8 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.sgn 1 4 = -1) (v13 : P.sgn 1 7 = -1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 6 1 4
  · exact clause303 P h v1 v2 v5 v6 v9 v10 hp v12 v14 v16
  · exact clause289 P h v0 v2 v3 v4 v6 v7 v8 v10 v11 hp v12 v13 v14 v15 v16 v17

private theorem clause305 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 4 5 = true) (v2 : P.lt 1 3 5 = false) (v3 : P.lt 1 4 6 = true) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = true) (v8 : P.lt 3 6 7 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 0 2 = true) (v11 : P.lt 4 2 6 = true) (v12 : P.lt 5 1 3 = true) (v13 : P.lt 5 0 3 = true) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 6 2 3 = true) (v16 : P.sgn 0 4 = 1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 1 3 = 1) (v19 : P.sgn 1 4 = -1) (v20 : P.sgn 2 4 = -1) (v21 : P.sgn 2 6 = 1) (v22 : P.sgn 3 5 = -1) (v23 : P.sgn 3 6 = 1) (v24 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 1 4
  · exact clause303 P h v1 v3 v4 v5 v9 v11 hp v19 v20 v24
  · exact clause295 P h v0 v2 v3 v5 v6 v7 v8 v10 v11 v12 v13 v14 hp v15 v16 v17 v18 v21 v22 v23 v24

private theorem clause306 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 4 5 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 7 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.sgn 1 4 = -1) (v12 : P.sgn 1 7 = -1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 4 6
  · exact clause302 P h v1 hp v4 v5 v8 v9 v11 v13 v15
  · exact clause304 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause307 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 4 5 = true) (v2 : P.lt 1 3 5 = false) (v3 : P.lt 2 4 5 = true) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 3 1 5 = true) (v6 : P.lt 3 1 7 = true) (v7 : P.lt 3 6 7 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 0 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 5 1 3 = true) (v12 : P.lt 5 0 3 = true) (v13 : P.lt 5 2 3 = true) (v14 : P.lt 6 2 3 = true) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 0 5 = -1) (v17 : P.sgn 1 3 = 1) (v18 : P.sgn 1 4 = -1) (v19 : P.sgn 2 4 = -1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 3 5 = -1) (v22 : P.sgn 3 6 = 1) (v23 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 1 4 6
  · exact clause302 P h v1 hp v3 v4 v8 v10 v18 v19 v23
  · exact clause305 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23

private theorem clause308 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 5 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause205 P h hp v1 v3 v0 v6 v7 v9 v5
  · exact clause193 P h hp v2 v6 v8 v4 v9

private theorem clause309 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 4 5 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 5 1 3 = true) (v11 : P.lt 5 0 3 = true) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 6 2 3 = true) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 1 3 = 1) (v17 : P.sgn 1 4 = -1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 6 = 1) (v20 : P.sgn 3 5 = -1) (v21 : P.sgn 3 6 = 1) (v22 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause307 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
  · exact clause196 P h hp v15 v20 v11

private theorem clause310 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 7 8
  · exact clause4 P h v0 hp v1
  · exact clause266 P h v0 v3 hp v2 v5 v6 v7 v4

private theorem clause311 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 4 5 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.sgn 1 4 = -1) (v12 : P.sgn 1 7 = -1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 7 8
  · exact clause306 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause3 P h v2 hp v3

private theorem clause312 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 5 8 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 5 3 8 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 8 = true) (v5 : P.lt 8 2 5 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 2 8
  · exact clause25 P h v1 v2 hp
  · exact clause122 P h v1 v3 v5 hp v6 v4 v7 v8 v0 v9

private theorem clause313 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 7 2 4 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 2 8
  · exact clause290 P h v0 v1 v2 v3 hp v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause26 P h v4 v5 hp

private theorem clause315 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause40 P h v3 v4 hp
  · exact clause151 P h v2 v3 v1 hp v5 v6 v0 v7

private theorem clause316 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause40 P h v3 v4 hp
  · exact clause207 P h v0 v1 hp v4 v5 v6 v2

private theorem clause317 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause208 P h v1 hp v3 v4 v6 v5
  · exact clause207 P h v0 v1 hp v3 v4 v6 v2

private theorem clause318 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 4 5
  · exact clause1 P h v0 hp v1
  · exact clause308 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause319 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.sgn 1 4 = -1) (v12 : P.sgn 1 7 = -1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 4 5
  · exact clause1 P h v0 hp v1
  · exact clause311 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause320 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 3 1 5 = true) (v4 : P.lt 3 1 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 1 2 = true) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 1 3 = true) (v10 : P.lt 5 0 3 = true) (v11 : P.lt 5 2 3 = true) (v12 : P.lt 6 2 3 = true) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 1 3 = 1) (v16 : P.sgn 1 4 = -1) (v17 : P.sgn 1 5 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 3 5 = -1) (v22 : P.sgn 3 6 = 1) (v23 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 1 4 5
  · exact clause206 P h v0 v3 hp v1 v17 v19 v21 v11
  · exact clause309 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v18 v20 v21 v22 v23

private theorem clause321 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 3 1 5 = true) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 2 3 = true) (v13 : P.sgn 1 4 = -1) (v14 : P.sgn 1 5 = 1) (v15 : P.sgn 1 7 = -1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 4 5
  · exact clause206 P h v1 v8 hp v4 v14 v17 v19 v12
  · exact clause311 P h v0 hp v2 v3 v4 v5 v6 v7 v9 v10 v11 v13 v15 v16 v18 v20 v21

private theorem clause322 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 7 = 1) : False := by
  rcases P.sgn_val 1 8 (by decide) with hp | hp
  · exact clause62 P h v0 v2 v1 v3 v5 hp
  · exact clause60 P h v2 v3 v4 hp

private theorem clause323 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 1 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 8 (by decide) with hp | hp
  · exact clause65 P h v3 v6 v2 v4 v7 v8 v0 hp v1
  · exact clause60 P h v5 v6 v7 hp

private theorem clause324 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 1 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 8 (by decide) with hp | hp
  · exact clause66 P h v3 v6 v2 v4 v7 v8 v0 hp v1
  · exact clause60 P h v5 v6 v7 hp

private theorem clause325 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 1 2 = false) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 8 (by decide) with hp | hp
  · exact clause67 P h v3 v5 v2 v6 v7 v0 hp v1
  · exact clause60 P h v4 v5 v6 hp

private theorem clause326 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 1 2 = false) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 8 (by decide) with hp | hp
  · exact clause70 P h v1 v2 v5 hp v0 v6
  · exact clause60 P h v3 v4 v5 hp

private theorem clause327 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 1 2 = false) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 8 (by decide) with hp | hp
  · exact clause71 P h v1 v2 v5 hp v0 v6
  · exact clause60 P h v3 v4 v5 hp

private theorem clause328 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 0 8 = -1) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 1 8 (by decide) with hp | hp
  · exact clause276 P h v0 v5 v3 hp
  · exact clause60 P h v1 v2 v4 hp

private theorem clause329 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause6 P h v0 hp v1
  · exact clause238 P h v1 hp v2 v6 v7 v3 v8 v4 v5

private theorem clause330 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause135 P h v3 v7 v8 v0 v9 v1 hp
  · exact clause238 P h v1 hp v2 v9 v10 v4 v11 v5 v6

private theorem clause331 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause236 P h v1 v3 hp v2 v7 v8 v4 v9 v5 v6
  · exact clause5 P h v0 hp v1

private theorem clause332 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause237 P h v1 v3 hp v2 v5 v6 v7 v4
  · exact clause5 P h v0 hp v1

private theorem clause333 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 5 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v0 v1 v4 hp
  · exact clause61 P h v0 v2 v1 v3 hp v5

private theorem clause334 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 1 3 = false) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 1 5 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v3 v4 v7 hp
  · exact clause63 P h v4 v5 v2 v6 v7 hp v0 v8 v1

private theorem clause335 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 1 5 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v3 v4 v6 hp
  · exact clause64 P h v4 v5 v2 v6 hp v0 v7 v1

private theorem clause336 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 1 3 = false) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 1 5 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v2 v3 v5 hp
  · exact clause68 P h v1 v4 v5 hp v0 v6

private theorem clause337 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 1 3 = false) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 1 5 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v2 v3 v5 hp
  · exact clause69 P h v1 v4 v5 hp v0 v6

private theorem clause338 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v1 v2 v4 hp
  · exact clause162 P h v0 v5 v3 hp

private theorem clause339 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v1 v2 v3 hp
  · exact clause163 P h v0 v4 hp

private theorem clause340 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.sgn 1 3 = 1) (v13 : P.sgn 1 7 = -1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v8 v9 v12 hp
  · exact clause319 P h v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 hp v13 v14 v15 v16 v17

private theorem clause341 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 3 1 5 = true) (v4 : P.lt 3 1 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 1 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 5 1 3 = true) (v11 : P.lt 5 0 3 = true) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 6 2 3 = true) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 1 3 = 1) (v17 : P.sgn 1 5 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 3 5 = -1) (v22 : P.sgn 3 6 = 1) (v23 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v6 v7 v16 hp
  · exact clause320 P h v0 v1 v2 v3 v4 v5 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 hp v17 v18 v19 v20 v21 v22 v23

private theorem clause342 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 3 1 5 = true) (v9 : P.lt 4 0 1 = false) (v10 : P.lt 4 1 2 = true) (v11 : P.lt 4 2 6 = true) (v12 : P.lt 4 2 7 = true) (v13 : P.lt 5 2 3 = true) (v14 : P.sgn 1 3 = 1) (v15 : P.sgn 1 5 = 1) (v16 : P.sgn 1 7 = -1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 3 5 = -1) (v21 : P.sgn 4 6 = -1) (v22 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause59 P h v9 v10 v14 hp
  · exact clause321 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 hp v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause343 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 1 3 = true) (v7 : P.lt 5 0 3 = true) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 3 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause194 P h v1 v0 v8 v10 v7 hp v6
  · exact clause333 P h v2 v3 v4 v5 v9 hp

private theorem clause344 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 0 1 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 1 3 = true) (v6 : P.lt 5 0 3 = true) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause195 P h v0 v7 v10 v6 hp v3 v5 v9
  · exact clause333 P h v1 v2 v3 v4 v8 hp

private theorem clause345 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 2 3 = true) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause197 P h v1 v0 v9 v10 v6 v7 hp
  · exact clause333 P h v2 v3 v4 v5 v8 hp

private theorem clause346 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 0 1 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause198 P h v0 v7 v8 hp v4 v5
  · exact clause333 P h v1 v2 v3 v4 v6 hp

private theorem clause347 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 5 0 1 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = true) (v9 : P.lt 5 0 3 = false) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 1 3 = 1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause318 P h v0 v1 v2 v3 v8 v9 v10 hp v12 v13
  · exact clause333 P h v4 v5 v6 v7 v11 hp

private theorem clause348 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 1 3 = false) (v8 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause334 P h v0 v1 v2 v3 v4 v6 v7 v8 hp
  · exact clause333 P h v3 v4 v5 v6 v8 hp

private theorem clause349 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause335 P h v0 v1 v2 v3 v4 v6 v7 hp
  · exact clause333 P h v3 v4 v5 v6 v7 hp

private theorem clause350 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 1 3 = false) (v7 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause336 P h v0 v1 v2 v3 v6 v7 hp
  · exact clause333 P h v2 v3 v4 v5 v7 hp

private theorem clause351 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 1 3 = false) (v7 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause337 P h v0 v1 v2 v3 v6 v7 hp
  · exact clause333 P h v2 v3 v4 v5 v7 hp

private theorem clause352 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 3 1 5 = true) (v4 : P.lt 3 1 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 1 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 5 0 1 = true) (v11 : P.lt 5 1 2 = false) (v12 : P.lt 5 1 3 = true) (v13 : P.lt 5 0 3 = true) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 6 2 3 = true) (v16 : P.sgn 0 4 = 1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 1 3 = 1) (v19 : P.sgn 2 4 = -1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = 1) (v22 : P.sgn 3 5 = -1) (v23 : P.sgn 3 6 = 1) (v24 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause341 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v12 v13 v14 v15 v16 v17 v18 hp v19 v20 v21 v22 v23 v24
  · exact clause333 P h v6 v7 v10 v11 v18 hp

private theorem clause353 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 3 1 5 = true) (v9 : P.lt 4 0 1 = false) (v10 : P.lt 4 1 2 = true) (v11 : P.lt 4 2 6 = true) (v12 : P.lt 4 2 7 = true) (v13 : P.lt 5 0 1 = true) (v14 : P.lt 5 1 2 = false) (v15 : P.lt 5 2 3 = true) (v16 : P.sgn 1 3 = 1) (v17 : P.sgn 1 7 = -1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 7 = -1) (v21 : P.sgn 3 5 = -1) (v22 : P.sgn 4 6 = -1) (v23 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause342 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v15 v16 hp v17 v18 v19 v20 v21 v22 v23
  · exact clause333 P h v9 v10 v13 v14 v16 hp

private theorem clause354 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 1 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v0 v1 v3 v4 v6 hp
  · exact clause256 P h v5 v7 v2 hp v1

private theorem clause355 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 1 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v1 v2 v4 v5 v7 hp
  · exact clause257 P h v0 v6 v8 v3 hp v1

private theorem clause356 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v2 v3 v5 v6 v8 hp
  · exact clause258 P h v1 v0 v7 v9 v4 hp v2

private theorem clause357 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 2 3 = true) (v7 : P.lt 8 0 1 = true) (v8 : P.lt 8 1 2 = false) (v9 : P.sgn 1 3 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v4 v5 v7 v8 v9 hp
  · exact clause310 P h v0 v1 v2 v3 v6 hp v10 v11

private theorem clause358 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) (v8 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v3 v4 v6 v7 v8 hp
  · exact clause323 P h v0 v1 v2 v4 v5 v6 v7 v8 hp

private theorem clause359 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) (v8 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v3 v4 v6 v7 v8 hp
  · exact clause324 P h v0 v1 v2 v4 v5 v6 v7 v8 hp

private theorem clause360 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v3 v4 v5 v6 v7 hp
  · exact clause325 P h v0 v1 v2 v4 v5 v6 v7 hp

private theorem clause361 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 1 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v2 v3 v5 v6 v7 hp
  · exact clause326 P h v0 v1 v4 v5 v6 v7 hp

private theorem clause362 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 1 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v2 v3 v5 v6 v7 hp
  · exact clause327 P h v0 v1 v4 v5 v6 v7 hp

private theorem clause363 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 7 0 1 = false) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 1 2 = false) (v16 : P.sgn 1 3 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v12 v13 v14 v15 v16 hp
  · exact clause340 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v16 hp v17 v18 v19 v20

private theorem clause364 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 3 1 5 = true) (v9 : P.lt 4 0 1 = false) (v10 : P.lt 4 1 2 = true) (v11 : P.lt 4 2 6 = true) (v12 : P.lt 4 2 7 = true) (v13 : P.lt 5 0 1 = true) (v14 : P.lt 5 1 2 = false) (v15 : P.lt 5 2 3 = true) (v16 : P.lt 7 0 1 = false) (v17 : P.lt 7 1 2 = true) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 1 2 = false) (v20 : P.sgn 1 3 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 4 6 = -1) (v26 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause322 P h v16 v17 v18 v19 v20 hp
  · exact clause353 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v20 hp v21 v22 v23 v24 v25 v26

private theorem clause366 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 8 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause11 P h hp v1 v0
  · exact clause240 P h hp v0 v6 v2 v7 v8 v3 v9 v4 v5

private theorem clause367 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 3 8 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause11 P h hp v1 v0
  · exact clause241 P h hp v0 v4 v2 v5 v6 v7 v3

private theorem clause368 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause138 P h v3 v6 v7 hp v5 v0
  · exact clause239 P h hp v0 v4 v1 v6 v8 v2 v9 v3

private theorem clause369 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause139 P h v2 v3 v5 v6 hp v4 v0
  · exact clause10 P h hp v1 v0

private theorem clause370 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 3 6 7 = false) : False := by
  cases hp : P.lt 3 5 7
  · exact clause12 P h v0 hp v2
  · exact clause15 P h v1 v3 hp

private theorem clause373 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause12 P h v0 hp v2
  · exact clause317 P h v1 hp v3 v4 v5 v6 v7

private theorem clause374 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause14 P h v0 v1 hp
  · exact clause316 P h v0 hp v2 v3 v4 v5 v6

private theorem clause375 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause14 P h v0 v1 hp
  · exact clause317 P h v0 hp v2 v3 v4 v5 v6

private theorem clause376 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 5 7 8 = true) (v5 : P.lt 8 5 6 = true) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause209 P h v0 hp v5 v6 v7 v3 v8 v2 v4
  · exact clause15 P h v0 v1 hp

private theorem clause377 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 5 7 8 = true) (v4 : P.lt 8 5 6 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 5 8 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause209 P h v0 hp v4 v5 v8 v2 v9 v1 v3
  · exact clause154 P h v1 v5 v6 v0 v7 hp

private theorem clause378 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 7 2 3 = true) (v9 : P.lt 7 3 4 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 2 4
  · exact clause38 P h v8 v9 hp
  · exact clause313 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v10 v11 v12 v13 v14

private theorem clause379 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 4 2 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 4
  · exact clause170 P h v0 hp v1 v3 v5 v7 v2
  · exact clause133 P h v2 hp v5 v4 v1 v6

private theorem clause380 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 2 4 8 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 2 7 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 5 3 8 = false) (v7 : P.lt 5 7 8 = true) (v8 : P.lt 6 2 4 = true) (v9 : P.lt 7 3 4 = false) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 4
  · exact clause171 P h v1 hp v2 v9 v11 v15
  · exact clause313 P h v0 v1 v3 v4 v5 v6 v7 v8 hp v10 v11 v12 v13 v14

private theorem clause382 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 4 2 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 4
  · exact clause260 P h v0 v7 v8 v3 v9 hp v4
  · exact clause133 P h v2 hp v6 v5 v1 v7

private theorem clause383 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 7 2 3 = false) (v9 : P.lt 7 3 4 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 4
  · exact clause260 P h v1 v14 v15 v8 v16 hp v9
  · exact clause313 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v10 v11 v12 v13 v14

private theorem clause386 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) (v8 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause35 P h v3 hp v5
  · exact clause358 P h v0 v1 v2 v3 v4 hp v6 v7 v8

private theorem clause388 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause35 P h v2 hp v4
  · exact clause361 P h v0 v1 v2 v3 hp v5 v6 v7

private theorem clause389 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause35 P h v2 hp v4
  · exact clause362 P h v0 v1 v2 v3 hp v5 v6 v7

private theorem clause390 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause37 P h v2 v3 hp
  · exact clause146 P h v0 hp v1 v3 v4 v5

private theorem clause391 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) (v8 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause37 P h v4 v5 hp
  · exact clause358 P h v0 v1 v2 v3 v4 hp v6 v7 v8

private theorem clause392 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) (v8 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause37 P h v4 v5 hp
  · exact clause359 P h v0 v1 v2 v3 v4 hp v6 v7 v8

private theorem clause393 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause37 P h v3 v4 hp
  · exact clause361 P h v0 v1 v2 v3 hp v5 v6 v7

private theorem clause394 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause37 P h v3 v4 hp
  · exact clause362 P h v0 v1 v2 v3 hp v5 v6 v7

private theorem clause395 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause143 P h v5 v0 hp v1 v8 v9 v2
  · exact clause358 P h v0 v1 v2 v3 v4 hp v6 v7 v8

private theorem clause396 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 0 3 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause140 P h v3 v0 v1 hp v4 v5
  · exact clause22 P h v2 hp v3

private theorem clause397 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = false) (v8 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause348 P h v0 v1 v2 v3 v4 v5 v6 hp v8
  · exact clause22 P h v5 hp v7

private theorem clause398 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 3 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause348 P h v0 v1 v2 v3 v4 v5 v6 hp v9
  · exact clause344 P h v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11

private theorem clause399 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause350 P h v0 v1 v2 v3 v4 v5 hp v7
  · exact clause22 P h v4 hp v6

private theorem clause401 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 0 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 5 0 1 = true) (v12 : P.lt 5 1 2 = false) (v13 : P.lt 5 0 3 = true) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 6 2 3 = true) (v16 : P.sgn 0 4 = 1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 1 3 = 1) (v19 : P.sgn 2 4 = -1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = 1) (v22 : P.sgn 3 5 = -1) (v23 : P.sgn 3 6 = 1) (v24 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause350 P h v0 v4 v7 v8 v11 v12 hp v18
  · exact clause352 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24

private theorem clause403 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 3 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause351 P h v0 v2 v3 v4 v5 v6 hp v9
  · exact clause343 P h v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10

private theorem clause404 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 5 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 5 8
  · exact clause7 P h v0 hp v1
  · exact clause121 P h v2 v3 v5 v6 v4 v7 v8 hp v9

private theorem clause405 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 8 2 5 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 5 8
  · exact clause7 P h v0 hp v1
  · exact clause204 P h hp v4 v5 v6 v2 v7 v3

private theorem clause406 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 5 3 8 = true) (v3 : P.lt 8 2 5 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 5 8
  · exact clause7 P h v0 hp v1
  · exact clause277 P h v1 hp v2 v4 v5 v3

private theorem clause407 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 5 3 8 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 5 8
  · exact clause7 P h v0 hp v1
  · exact clause278 P h v1 hp v2 v3 v4

private theorem clause408 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 8 = false) (v6 : P.lt 8 2 5 = false) (v7 : P.lt 8 2 6 = false) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 5 8 = 1) (v10 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 2 5 8
  · exact clause7 P h v0 hp v1
  · exact clause279 P h hp v2 v4 v3 v5 v8 v9 v6 v10 v7

private theorem clause409 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 5 3 8 = true) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 8 = true) (v6 : P.lt 8 2 5 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 5 8
  · exact clause7 P h v0 hp v1
  · exact clause312 P h hp v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause412 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 8 2 5 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 5 8
  · exact clause131 P h v2 v4 v5 v6 v8 v7 v1 v9 v0 hp v10
  · exact clause203 P h hp v5 v9 v11 v3 v12

private theorem clause416 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 5 7 8 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause153 P h hp v4 v5 v0 v6 v1
  · exact clause28 P h hp v3 v2

private theorem clause418 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause315 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause152 P h v1 v2 hp v4 v5 v0 v6

private theorem clause421 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 5 7 8 = true) (v5 : P.lt 7 4 5 = true) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause373 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause28 P h hp v4 v3

private theorem clause422 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 5 7 8 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 4 5 = true) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause374 P h v0 v1 hp v4 v5 v6 v7
  · exact clause28 P h hp v3 v2

private theorem clause423 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 5 7 8 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause375 P h v0 v1 hp v4 v5 v6 v7
  · exact clause28 P h hp v3 v2

private theorem clause424 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 5 7 8 = true) (v4 : P.lt 8 5 6 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause376 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause28 P h hp v3 v2

private theorem clause425 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 8 5 6 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause377 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause28 P h hp v2 v1

private theorem clause426 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 6 4 8 = false) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause176 P h v3 v2 v4 v5 hp
  · exact clause20 P h v0 hp v1

private theorem clause427 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 6 4 8 = false) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause176 P h v3 v2 v5 v6 hp
  · exact clause246 P h v0 hp v4 v5 v1 v7

private theorem clause428 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 4 8 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 6 = -1) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause176 P h v1 v0 v2 v3 hp
  · exact clause272 P h hp v3 v4 v1

private theorem clause429 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 6 4 8 = true) (v3 : P.sgn 4 6 = -1) (v4 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause179 P h v2 v3 v4 hp
  · exact clause20 P h v0 hp v1

private theorem clause430 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 6 4 8 = true) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause179 P h v2 v4 v5 hp
  · exact clause246 P h v0 hp v3 v4 v1 v6

private theorem clause431 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 4 8 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 6 = -1) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause179 P h v0 v2 v3 hp
  · exact clause272 P h hp v3 v4 v1

private theorem clause433 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 6 4 8 = true) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 4 6 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause180 P h v2 v4 v5 hp
  · exact clause245 P h v0 hp v3 v4 v1 v6

private theorem clause434 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 4 8 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause180 P h v0 v2 v3 hp
  · exact clause272 P h hp v3 v4 v1

private theorem clause436 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause271 P h hp v2 v3 v0
  · exact clause175 P h v0 v1 v2 hp

private theorem clause437 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 4 8 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause271 P h hp v3 v4 v1
  · exact clause178 P h v1 v0 v2 v3 hp

private theorem clause438 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 4 6 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = 1) (v7 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause271 P h hp v5 v6 v2
  · exact clause245 P h v0 hp v3 v4 v1 v7

private theorem clause440 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 2 8 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause274 P h hp v2 v1
  · exact clause47 P h v0 v1 hp

private theorem clause441 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause275 P h hp v2
  · exact clause47 P h v0 v1 hp

private theorem clause444 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause53 P h v0 v2 v1 v3 v4 hp
  · exact clause48 P h v2 v3 hp

private theorem clause445 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause57 P h v0 hp v3
  · exact clause48 P h v1 v2 hp

private theorem clause447 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause300 P h v0 v1 hp v4 v5 v6
  · exact clause48 P h v2 v3 hp

private theorem clause448 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause301 P h v0 hp v3 v4 v5 v6
  · exact clause48 P h v1 v2 hp

private theorem clause450 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause275 P h hp v5
  · exact clause52 P h v0 v2 v1 v3 v4 hp

private theorem clause453 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause275 P h hp v1
  · exact clause273 P h hp v1 v0

private theorem clause455 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 0 8 (by decide) with hp | hp
  · exact clause275 P h hp v4
  · exact clause328 P h v0 v1 v2 hp v3 v4

private theorem clause456 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause141 P h v2 v0 v1 hp v3
  · exact clause58 P h hp

private theorem clause457 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause338 P h v0 v1 v2 v3 hp v4
  · exact clause58 P h hp

private theorem clause458 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause339 P h v0 v1 v2 hp v3
  · exact clause58 P h hp

private theorem clause459 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 2 3 = true) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause345 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9
  · exact clause58 P h hp

private theorem clause460 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 0 1 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause346 P h v0 v1 v2 v3 v4 v5 hp v6 v7
  · exact clause58 P h hp

private theorem clause461 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 4 0 1 = false) (v5 : P.lt 4 1 2 = true) (v6 : P.lt 5 0 1 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = true) (v9 : P.lt 5 0 3 = false) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause347 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12
  · exact clause58 P h hp

private theorem clause462 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause349 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause58 P h hp

private theorem clause463 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 1 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause354 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause58 P h hp

private theorem clause464 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 1 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause355 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause58 P h hp

private theorem clause465 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause356 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8
  · exact clause58 P h hp

private theorem clause466 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 2 3 = true) (v7 : P.lt 8 0 1 = true) (v8 : P.lt 8 1 2 = false) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause357 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10
  · exact clause58 P h hp

private theorem clause467 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause360 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause58 P h hp

private theorem clause468 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 7 0 1 = false) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 1 2 = false) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 4 6 = -1) (v19 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause363 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp v16 v17 v18 v19
  · exact clause58 P h hp

private theorem clause469 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 1 3 8 = false) (v4 : P.lt 2 4 5 = true) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = true) (v7 : P.lt 2 7 8 = false) (v8 : P.lt 3 1 5 = true) (v9 : P.lt 4 0 1 = false) (v10 : P.lt 4 1 2 = true) (v11 : P.lt 4 2 6 = true) (v12 : P.lt 4 2 7 = true) (v13 : P.lt 5 0 1 = true) (v14 : P.lt 5 1 2 = false) (v15 : P.lt 5 2 3 = true) (v16 : P.lt 7 0 1 = false) (v17 : P.lt 7 1 2 = true) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 1 2 = false) (v20 : P.sgn 2 4 = -1) (v21 : P.sgn 2 5 = 1) (v22 : P.sgn 2 7 = -1) (v23 : P.sgn 3 5 = -1) (v24 : P.sgn 4 6 = -1) (v25 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause364 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 hp v20 v21 v22 v23 v24 v25
  · exact clause58 P h hp

private theorem clause471 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause386 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause58 P h hp

private theorem clause473 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause388 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause58 P h hp

private theorem clause474 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause389 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause58 P h hp

private theorem clause475 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause390 P h v0 v1 v2 v3 hp v4
  · exact clause58 P h hp

private theorem clause476 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause391 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause58 P h hp

private theorem clause477 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 3 8 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause392 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause58 P h hp

private theorem clause478 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause393 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause58 P h hp

private theorem clause479 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause394 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause58 P h hp

private theorem clause480 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 3 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause395 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8
  · exact clause58 P h hp

private theorem clause481 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 0 3 = false) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause396 P h v0 v1 v2 v3 hp v4
  · exact clause58 P h hp

private theorem clause482 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause397 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause58 P h hp

private theorem clause483 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause398 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10
  · exact clause58 P h hp

private theorem clause484 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 1 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 3 = false) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause399 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause58 P h hp

private theorem clause486 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 0 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 5 0 1 = true) (v12 : P.lt 5 1 2 = false) (v13 : P.lt 5 0 3 = true) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 6 2 3 = true) (v16 : P.sgn 0 4 = 1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 3 5 = -1) (v22 : P.sgn 3 6 = 1) (v23 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause401 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 hp v18 v19 v20 v21 v22 v23
  · exact clause58 P h hp

private theorem clause488 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause403 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9
  · exact clause58 P h hp

private theorem clause489 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.sgn 2 8 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause455 P h v0 v1 v2 hp v3
  · exact clause58 P h hp

private theorem clause490 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause465 P h hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause467 P h hp v0 v1 v2 v3 v5 v6

private theorem clause492 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 1 2 = false) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause466 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause477 P h hp v0 v2 v3 v4 v5 v6 v7

private theorem clause493 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 1 3 8 = false) (v3 : P.lt 2 4 5 = true) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 2 4 7 = true) (v6 : P.lt 2 7 8 = false) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 7 0 1 = false) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 3 = true) (v15 : P.lt 8 0 1 = true) (v16 : P.lt 8 1 2 = false) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause471 P h hp v2 v7 v12 v13 v14 v15 v16
  · exact clause468 P h v0 v1 hp v2 v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v15 v16 v17 v18 v19 v20

private theorem clause494 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 3 8 = false) (v3 : P.lt 2 4 5 = true) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 2 4 7 = true) (v6 : P.lt 2 7 8 = false) (v7 : P.lt 3 1 5 = true) (v8 : P.lt 3 1 7 = false) (v9 : P.lt 4 0 1 = false) (v10 : P.lt 4 1 2 = true) (v11 : P.lt 4 2 6 = true) (v12 : P.lt 4 2 7 = true) (v13 : P.lt 5 0 1 = true) (v14 : P.lt 5 1 2 = false) (v15 : P.lt 5 2 3 = true) (v16 : P.lt 7 0 1 = false) (v17 : P.lt 7 1 2 = true) (v18 : P.lt 7 0 3 = true) (v19 : P.lt 8 0 1 = true) (v20 : P.lt 8 1 2 = false) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 4 6 = -1) (v26 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause471 P h hp v2 v8 v16 v17 v18 v19 v20
  · exact clause469 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v19 v20 v21 v22 v23 v24 v25 v26

private theorem clause498 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 8 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause476 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause475 P h hp v0 v3 v4 v7

private theorem clause499 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 1 3 8 = false) (v3 : P.lt 2 4 5 = true) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 2 4 7 = true) (v6 : P.lt 2 7 8 = false) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 7 0 1 = false) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 3 = false) (v15 : P.lt 8 0 1 = true) (v16 : P.lt 8 1 2 = false) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause480 P h hp v2 v7 v12 v13 v14 v15 v16 v19
  · exact clause468 P h v0 v1 hp v2 v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v15 v16 v17 v18 v20 v21

private theorem clause500 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 1 3 8 = false) (v3 : P.lt 2 4 5 = true) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 2 4 7 = true) (v6 : P.lt 2 7 8 = false) (v7 : P.lt 3 1 5 = true) (v8 : P.lt 3 1 7 = false) (v9 : P.lt 4 0 1 = false) (v10 : P.lt 4 1 2 = true) (v11 : P.lt 4 2 6 = true) (v12 : P.lt 4 2 7 = true) (v13 : P.lt 5 0 1 = true) (v14 : P.lt 5 1 2 = false) (v15 : P.lt 5 2 3 = true) (v16 : P.lt 7 0 1 = false) (v17 : P.lt 7 1 2 = true) (v18 : P.lt 7 0 3 = false) (v19 : P.lt 8 0 1 = true) (v20 : P.lt 8 1 2 = false) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 3 7 = 1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause480 P h hp v2 v8 v16 v17 v18 v19 v20 v25
  · exact clause469 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v14 v15 v16 v17 v19 v20 v21 v22 v23 v24 v26 v27

private theorem clause501 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 8 2 5
  · exact clause404 P h v0 v1 v2 v4 v5 hp v6 v7 v8 v9
  · exact clause405 P h v0 v1 v2 v3 hp v8 v10 v11

private theorem clause502 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 5 3 8 = true) (v3 : P.lt 8 2 6 = false) (v4 : P.lt 8 5 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 8 2 5
  · exact clause406 P h v0 v1 v2 hp v5 v6
  · exact clause43 P h hp v4 v3

private theorem clause503 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 5 3 8 = true) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 8 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 8 2 5
  · exact clause406 P h v0 v1 v3 hp v7 v10
  · exact clause409 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9

private theorem clause504 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 8 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.lt 8 5 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 5 8 = 1) (v10 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 2 5
  · exact clause408 P h v0 v1 v2 v3 v4 v5 hp v6 v8 v9 v10
  · exact clause43 P h hp v7 v6

private theorem clause506 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.lt 8 5 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 8 2 5
  · exact clause412 P h v0 v1 v2 v3 v4 hp v5 v7 v8 v9 v10 v11 v12
  · exact clause43 P h hp v6 v5

private theorem clause510 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 1 2 = false) : False := by
  cases hp : P.lt 1 3 8
  · exact clause473 P h hp v0 v1 v2 v3 v4 v5
  · exact clause474 P h hp v0 v1 v2 v3 v4 v5

private theorem clause511 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 1 2 = false) : False := by
  cases hp : P.lt 1 3 8
  · exact clause478 P h hp v0 v1 v2 v3 v4 v5
  · exact clause479 P h hp v0 v1 v2 v3 v4 v5

private theorem clause512 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 1 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 8
  · exact clause490 P h hp v0 v1 v2 v3 v4 v5 v6 v8
  · exact clause489 P h hp v4 v5 v7

private theorem clause513 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = true) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 1 2 = false) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 8
  · exact clause493 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17 v18 v19 v20
  · exact clause489 P h hp v14 v15 v16

private theorem clause515 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 0 1 = true) (v13 : P.lt 5 1 2 = false) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 7 0 1 = false) (v16 : P.lt 7 1 2 = true) (v17 : P.lt 7 0 3 = true) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 1 2 = false) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 4 6 = -1) (v26 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 8
  · exact clause494 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v21 v22 v23 v24 v25 v26
  · exact clause489 P h hp v18 v19 v20

private theorem clause519 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 1 2 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 8
  · exact clause498 P h hp v0 v1 v2 v3 v4 v5 v7
  · exact clause489 P h hp v4 v5 v6

private theorem clause520 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 1 2 = false) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 8
  · exact clause498 P h hp v1 v2 v3 v4 v5 v6 v8
  · exact clause492 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause521 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 1 2 = false) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 8
  · exact clause499 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17 v18 v19 v20 v21
  · exact clause489 P h hp v14 v15 v16

private theorem clause522 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 0 1 = true) (v13 : P.lt 5 1 2 = false) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 7 0 1 = false) (v16 : P.lt 7 1 2 = true) (v17 : P.lt 7 0 3 = false) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 1 2 = false) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 3 7 = 1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 8
  · exact clause500 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v21 v22 v23 v24 v25 v26 v27
  · exact clause489 P h hp v18 v19 v20

private theorem clause523 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 4 2 7 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause9 P h hp v2 v1
  · exact clause132 P h v3 v5 v4 v6 v8 v7 v1 v9 v0 v10 hp v2

private theorem clause526 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause9 P h hp v1 v0
  · exact clause379 P h hp v0 v2 v3 v4 v5 v6 v7

private theorem clause527 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 4 2 7 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 5 3 8 = false) (v7 : P.lt 5 7 8 = true) (v8 : P.lt 6 2 4 = true) (v9 : P.lt 7 3 4 = false) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause9 P h hp v2 v1
  · exact clause380 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause528 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause9 P h hp v1 v0
  · exact clause382 P h hp v0 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause530 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = true) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 1 2 = false) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause9 P h hp v5 v4
  · exact clause513 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause531 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 0 1 = true) (v13 : P.lt 5 1 2 = false) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 7 0 1 = false) (v16 : P.lt 7 1 2 = true) (v17 : P.lt 7 0 3 = true) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 1 2 = false) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 4 6 = -1) (v26 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause9 P h hp v5 v4
  · exact clause515 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26

private theorem clause532 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 1 2 = false) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause9 P h hp v5 v4
  · exact clause521 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause533 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 0 1 = true) (v13 : P.lt 5 1 2 = false) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 7 0 1 = false) (v16 : P.lt 7 1 2 = true) (v17 : P.lt 7 0 3 = false) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 1 2 = false) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 3 7 = 1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause9 P h hp v5 v4
  · exact clause522 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27

private theorem clause535 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 3 4 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause168 P h v0 v3 hp v4 v6 v7 v10 v1 v11 v2
  · exact clause261 P h hp v8 v9 v5 v11 v6

private theorem clause536 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 2 3 = true) (v9 : P.lt 7 3 4 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause168 P h v0 v6 hp v7 v9 v11 v15 v1 v16 v2
  · exact clause378 P h v0 hp v1 v2 v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v14

private theorem clause537 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 2 3 = false) (v9 : P.lt 7 3 4 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause168 P h v0 v6 hp v7 v9 v11 v16 v1 v17 v2
  · exact clause383 P h v0 hp v1 v2 v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v14 v15 v17

private theorem clause538 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 8 = false) (v1 : P.lt 4 2 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause169 P h hp v0 v2 v4 v6
  · exact clause134 P h v1 v4 v3 v5 hp v0

private theorem clause539 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause42 P h v0 hp v1
  · exact clause77 P h v1 hp v2

private theorem clause540 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause76 P h v1 hp v2
  · exact clause41 P h v0 hp v1

private theorem clause541 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause104 P h v1 v3 v0 hp v5 v4
  · exact clause41 P h v2 hp v3

private theorem clause542 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause105 P h v1 v2 v0 hp v4 v3
  · exact clause77 P h v2 hp v3

private theorem clause543 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause106 P h v1 v2 v0 hp v4 v3
  · exact clause77 P h v2 hp v3

private theorem clause544 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause107 P h v1 v3 v0 hp v5 v4
  · exact clause41 P h v2 hp v3

private theorem clause545 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause108 P h v1 v2 v0 hp v4 v3
  · exact clause77 P h v2 hp v3

private theorem clause546 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause109 P h v1 v2 v0 hp v4 v3
  · exact clause77 P h v2 hp v3

private theorem clause547 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause463 P h v0 v1 v2 v3 hp v5 v6
  · exact clause41 P h v3 hp v4

private theorem clause548 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause463 P h v0 v1 v2 v3 hp v5 v7
  · exact clause77 P h v4 hp v6

private theorem clause549 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause464 P h v0 v1 v2 v3 v4 hp v6 v7
  · exact clause41 P h v4 hp v5

private theorem clause550 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause464 P h v0 v1 v2 v3 v4 hp v6 v8
  · exact clause77 P h v5 hp v7

private theorem clause551 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) : False := by
  cases hp : P.lt 8 1 2
  · exact clause510 P h v0 v1 v2 v3 v4 hp
  · exact clause41 P h v4 hp v5

private theorem clause552 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause510 P h v0 v1 v2 v3 v4 hp
  · exact clause77 P h v5 hp v6

private theorem clause554 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause511 P h v0 v1 v2 v3 v4 hp
  · exact clause77 P h v5 hp v6

private theorem clause555 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause512 P h v0 v1 v2 v3 v4 hp v6 v7 v8
  · exact clause41 P h v4 hp v5

private theorem clause556 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause519 P h v0 v1 v2 v3 v4 hp v6 v7
  · exact clause41 P h v4 hp v5

private theorem clause558 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 0 2 = true) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause520 P h v0 v1 v2 v3 v4 v5 hp v8 v9
  · exact clause77 P h v6 hp v7

private theorem clause559 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = true) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 0 2 = false) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause530 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v16 v17 v18 v19 v20
  · exact clause41 P h v14 hp v15

private theorem clause560 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 0 1 = true) (v13 : P.lt 5 1 2 = false) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 7 0 1 = false) (v16 : P.lt 7 1 2 = true) (v17 : P.lt 7 0 3 = true) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 0 2 = false) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 4 6 = -1) (v26 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause531 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 hp v20 v21 v22 v23 v24 v25 v26
  · exact clause41 P h v18 hp v19

private theorem clause561 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 1 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 0 2 = false) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause532 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v16 v17 v18 v19 v20 v21
  · exact clause41 P h v14 hp v15

private theorem clause562 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 1 = false) (v9 : P.lt 4 1 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 0 1 = true) (v13 : P.lt 5 1 2 = false) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 7 0 1 = false) (v16 : P.lt 7 1 2 = true) (v17 : P.lt 7 0 3 = false) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 0 2 = false) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 3 7 = 1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 1 2
  · exact clause533 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 hp v20 v21 v22 v23 v24 v25 v26 v27
  · exact clause41 P h v18 hp v19

private theorem clause563 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause17 P h hp v0 v1
  · exact clause46 P h hp v1 v2

private theorem clause564 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause45 P h hp v1 v2
  · exact clause16 P h hp v0 v1

private theorem clause565 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause49 P h hp v2 v1 v3 v4 v5
  · exact clause16 P h hp v0 v1

private theorem clause566 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause50 P h hp v1 v0 v2 v3 v4
  · exact clause46 P h hp v0 v3

private theorem clause567 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause51 P h hp v1 v0 v2 v3 v4
  · exact clause46 P h hp v0 v3

private theorem clause568 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause457 P h v0 hp v1 v3 v4
  · exact clause46 P h hp v2 v3

private theorem clause569 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause458 P h v0 hp v1 v3
  · exact clause16 P h hp v1 v2

private theorem clause571 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 2 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause459 P h v0 v1 hp v2 v4 v5 v6 v8 v9 v10
  · exact clause46 P h hp v3 v7

private theorem clause572 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 1 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause460 P h v0 hp v1 v3 v4 v5 v6 v7
  · exact clause16 P h hp v1 v2

private theorem clause575 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 4 1 2 = true) (v5 : P.lt 4 0 2 = true) (v6 : P.lt 5 0 1 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = true) (v9 : P.lt 5 0 3 = false) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause461 P h v0 v1 v2 v3 hp v4 v6 v7 v8 v9 v11 v12 v13
  · exact clause46 P h hp v5 v10

private theorem clause576 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) : False := by
  cases hp : P.lt 4 0 1
  · exact clause462 P h v0 v1 v2 hp v3 v5 v6
  · exact clause16 P h hp v3 v4

private theorem clause579 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = false) (v8 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause482 P h v0 v1 v2 hp v3 v5 v6 v7
  · exact clause46 P h hp v4 v8

private theorem clause581 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause483 P h v0 v1 v2 hp v3 v5 v6 v7 v9 v10 v11
  · exact clause46 P h hp v4 v8

private theorem clause583 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause484 P h v0 v1 hp v2 v4 v5 v6
  · exact clause46 P h hp v3 v7

private theorem clause586 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 5 0 1 = true) (v11 : P.lt 5 1 2 = false) (v12 : P.lt 5 0 3 = true) (v13 : P.lt 5 2 3 = true) (v14 : P.lt 6 2 3 = true) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 0 5 = -1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 6 = 1) (v20 : P.sgn 3 5 = -1) (v21 : P.sgn 3 6 = 1) (v22 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause486 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
  · exact clause46 P h hp v8 v15

private theorem clause589 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 3 = true) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause488 P h v0 v1 v2 hp v3 v5 v6 v7 v8 v9
  · exact clause16 P h hp v3 v4

private theorem clause592 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = true) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 0 2 = false) (v16 : P.sgn 0 4 = 1) (v17 : P.sgn 2 8 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause559 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v9 v10 v11 v12 v13 v14 v15 v17 v18 v19 v20 v21
  · exact clause46 P h hp v8 v16

private theorem clause594 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 0 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 0 1 = true) (v13 : P.lt 5 1 2 = false) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 7 0 1 = false) (v16 : P.lt 7 1 2 = true) (v17 : P.lt 7 0 3 = true) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 0 2 = false) (v20 : P.sgn 0 4 = 1) (v21 : P.sgn 2 8 = 1) (v22 : P.sgn 2 4 = -1) (v23 : P.sgn 2 5 = 1) (v24 : P.sgn 2 7 = -1) (v25 : P.sgn 3 5 = -1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause560 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v21 v22 v23 v24 v25 v26 v27
  · exact clause46 P h hp v9 v20

private theorem clause596 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 1 2 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 7 0 1 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 3 = false) (v14 : P.lt 8 0 1 = true) (v15 : P.lt 8 0 2 = false) (v16 : P.sgn 0 4 = 1) (v17 : P.sgn 2 8 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 4 6 = -1) (v22 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause561 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v9 v10 v11 v12 v13 v14 v15 v17 v18 v19 v20 v21 v22
  · exact clause46 P h hp v8 v16

private theorem clause598 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 1 2 = true) (v9 : P.lt 4 0 2 = true) (v10 : P.lt 4 2 6 = true) (v11 : P.lt 4 2 7 = true) (v12 : P.lt 5 0 1 = true) (v13 : P.lt 5 1 2 = false) (v14 : P.lt 5 2 3 = true) (v15 : P.lt 7 0 1 = false) (v16 : P.lt 7 1 2 = true) (v17 : P.lt 7 0 3 = false) (v18 : P.lt 8 0 1 = true) (v19 : P.lt 8 0 2 = false) (v20 : P.sgn 0 4 = 1) (v21 : P.sgn 2 8 = 1) (v22 : P.sgn 2 4 = -1) (v23 : P.sgn 2 5 = 1) (v24 : P.sgn 2 7 = -1) (v25 : P.sgn 3 5 = -1) (v26 : P.sgn 3 7 = 1) (v27 : P.sgn 4 6 = -1) (v28 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause562 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v21 v22 v23 v24 v25 v26 v27 v28
  · exact clause46 P h hp v9 v20

private theorem clause599 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause226 P h v2 v5 hp v4 v1
  · exact clause157 P h hp v2 v3 v0

private theorem clause600 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause226 P h v6 v8 hp v7 v3
  · exact clause367 P h v0 v1 v2 hp v4 v5 v6 v8

private theorem clause601 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 6 4 8 = false) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause247 P h v0 v3 v4 hp
  · exact clause32 P h v1 v2 hp

private theorem clause602 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause247 P h v0 v1 v3 hp
  · exact clause155 P h hp v1 v2 v0

private theorem clause603 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 6 4 8 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause280 P h v0 v2 v1 hp v5 v6
  · exact clause32 P h v3 v4 hp

private theorem clause606 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 6 4 8 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause281 P h v0 v2 v1 hp v5 v6
  · exact clause32 P h v3 v4 hp

private theorem clause607 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 6 2 8 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause281 P h v0 v3 v1 hp v4 v7
  · exact clause156 P h hp v5 v6 v2

private theorem clause609 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 6 4 8 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause282 P h v0 v1 hp v4 v5
  · exact clause32 P h v2 v3 hp

private theorem clause610 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause282 P h v0 v1 hp v3 v6
  · exact clause156 P h hp v4 v5 v2

private theorem clause614 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause366 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v9
  · exact clause155 P h hp v7 v8 v2

private theorem clause615 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 6 4 8 = false) (v7 : P.lt 8 2 6 = false) (v8 : P.lt 8 5 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 5 8 = 1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause504 P h v0 v1 v2 v3 v4 hp v7 v8 v9 v10 v11
  · exact clause32 P h v5 v6 hp

private theorem clause616 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 8 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.lt 8 5 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 5 8 = 1) (v12 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 3 8
  · exact clause504 P h v0 v1 v2 v4 v5 hp v6 v7 v8 v11 v12
  · exact clause156 P h hp v9 v10 v3

private theorem clause624 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 3 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause149 P h v4 v6 v7 hp
  · exact clause329 P h v0 v1 hp v2 v3 v4 v5 v7 v8

private theorem clause625 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause149 P h v5 v9 v10 hp
  · exact clause330 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v10 v11

private theorem clause626 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause149 P h v5 v7 v8 hp
  · exact clause331 P h v0 v1 hp v2 v3 v4 v5 v6 v8 v9

private theorem clause627 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause149 P h v3 v5 v6 hp
  · exact clause332 P h v0 v1 hp v2 v3 v4 v6 v7

private theorem clause628 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause243 P h hp v2 v3 v0
  · exact clause150 P h v0 v1 v2 hp

private theorem clause632 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 8 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause243 P h hp v6 v7 v3
  · exact clause423 P h hp v0 v1 v2 v4 v5 v8 v9

private theorem clause640 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 5 7 8 = true) (v5 : P.lt 7 4 5 = true) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause370 P h v0 hp v1 v2
  · exact clause421 P h v0 hp v1 v3 v4 v5 v6 v7 v8

private theorem clause644 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause416 P h hp v0 v1 v2 v5 v6 v7
  · exact clause422 P h hp v0 v1 v2 v3 v4 v5 v8

private theorem clause646 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause418 P h hp v0 v1 v2 v3 v4 v5
  · exact clause244 P h hp v4 v6 v0

private theorem clause650 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 5 6 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 8 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause424 P h hp v0 v1 v2 v4 v5 v8 v9
  · exact clause244 P h hp v6 v7 v3

private theorem clause653 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.lt 8 5 6 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 5 8 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause425 P h hp v1 v2 v4 v5 v6 v7 v8 v9
  · exact clause423 P h hp v0 v1 v2 v3 v5 v8 v9

private theorem clause654 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v0 hp v3
  · exact clause78 P h v0 v2 hp v1 v3 v4

private theorem clause655 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v0 hp v3
  · exact clause79 P h v0 v2 hp v1 v3 v4

private theorem clause656 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v0 hp v3
  · exact clause80 P h v0 v2 hp v1 v3 v4

private theorem clause657 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v0 hp v2
  · exact clause564 P h hp v0 v1

private theorem clause658 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v0 hp v5
  · exact clause565 P h hp v0 v1 v2 v3 v4

private theorem clause659 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v1 hp v2
  · exact clause569 P h v0 hp v1 v2

private theorem clause661 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v1 hp v5
  · exact clause572 P h v0 hp v1 v2 v3 v4 v6 v7

private theorem clause662 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v3 hp v6
  · exact clause576 P h v0 v1 v2 hp v3 v4 v5

private theorem clause664 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 3 = true) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause74 P h v3 hp v8
  · exact clause589 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v9

private theorem clause665 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v0 v1
  · exact clause75 P h v0 hp v2

private theorem clause666 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v0 v3
  · exact clause81 P h v0 v2 hp v1 v4 v5

private theorem clause667 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v0 v3
  · exact clause82 P h v0 v2 hp v1 v4 v5

private theorem clause668 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v0 v3
  · exact clause83 P h v0 v2 hp v1 v4 v5

private theorem clause669 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v1 v2
  · exact clause568 P h v0 hp v1 v2 v3

private theorem clause670 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 1 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v2 v6
  · exact clause571 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause672 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 5 0 1 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 2 = true) (v8 : P.lt 5 0 3 = false) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v4 v9
  · exact clause575 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause674 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v3 v7
  · exact clause579 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause675 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 1 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v3 v7
  · exact clause581 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause676 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 1 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 3 = false) (v6 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v2 v6
  · exact clause583 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause678 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 0 1 = true) (v10 : P.lt 5 1 2 = false) (v11 : P.lt 5 0 3 = true) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 6 2 3 = true) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 6 = 1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v7 v14
  · exact clause586 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause681 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 3 = true) (v13 : P.lt 8 0 1 = true) (v14 : P.lt 8 0 2 = false) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v7 v15
  · exact clause592 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause682 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 5 0 1 = true) (v12 : P.lt 5 1 2 = false) (v13 : P.lt 5 2 3 = true) (v14 : P.lt 7 0 1 = false) (v15 : P.lt 7 1 2 = true) (v16 : P.lt 7 0 3 = true) (v17 : P.lt 8 0 1 = true) (v18 : P.lt 8 0 2 = false) (v19 : P.sgn 0 4 = 1) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 4 6 = -1) (v26 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v8 v19
  · exact clause594 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26

private theorem clause683 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 7 0 1 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 8 0 1 = true) (v14 : P.lt 8 0 2 = false) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v7 v15
  · exact clause596 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause684 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 5 0 1 = true) (v12 : P.lt 5 1 2 = false) (v13 : P.lt 5 2 3 = true) (v14 : P.lt 7 0 1 = false) (v15 : P.lt 7 1 2 = true) (v16 : P.lt 7 0 3 = false) (v17 : P.lt 8 0 1 = true) (v18 : P.lt 8 0 2 = false) (v19 : P.sgn 0 4 = 1) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 3 7 = 1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause563 P h hp v8 v19
  · exact clause598 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27

private theorem clause685 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause566 P h v0 hp v2 v3 v4
  · exact clause21 P h hp v1 v2

private theorem clause687 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause566 P h v2 hp v4 v6 v7
  · exact clause670 P h v0 v1 v2 hp v3 v5 v6 v7 v8 v9

private theorem clause690 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause566 P h v3 hp v5 v7 v8
  · exact clause674 P h v0 v1 v2 v3 hp v4 v6 v7

private theorem clause691 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause566 P h v3 hp v5 v7 v8
  · exact clause675 P h v0 v1 v2 v3 hp v4 v6 v7 v8 v9 v10

private theorem clause692 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 0 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause566 P h v2 hp v4 v6 v7
  · exact clause676 P h v0 v1 v2 hp v3 v5 v6

private theorem clause694 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 5 0 3 = true) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 6 2 3 = true) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 6 = 1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause566 P h v7 hp v10 v14 v15
  · exact clause678 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause697 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 5 1 2 = false) (v12 : P.lt 5 0 2 = false) (v13 : P.lt 5 2 3 = true) (v14 : P.lt 7 0 1 = false) (v15 : P.lt 7 1 2 = true) (v16 : P.lt 7 0 3 = true) (v17 : P.lt 8 0 1 = true) (v18 : P.lt 8 0 2 = false) (v19 : P.sgn 0 4 = 1) (v20 : P.sgn 0 5 = -1) (v21 : P.sgn 2 8 = 1) (v22 : P.sgn 2 4 = -1) (v23 : P.sgn 2 5 = 1) (v24 : P.sgn 2 7 = -1) (v25 : P.sgn 3 5 = -1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause566 P h v8 hp v12 v19 v20
  · exact clause682 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v13 v14 v15 v16 v17 v18 v19 v21 v22 v23 v24 v25 v26 v27

private theorem clause698 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 5 1 2 = false) (v12 : P.lt 5 0 2 = false) (v13 : P.lt 5 2 3 = true) (v14 : P.lt 7 0 1 = false) (v15 : P.lt 7 1 2 = true) (v16 : P.lt 7 0 3 = false) (v17 : P.lt 8 0 1 = true) (v18 : P.lt 8 0 2 = false) (v19 : P.sgn 0 4 = 1) (v20 : P.sgn 0 5 = -1) (v21 : P.sgn 2 8 = 1) (v22 : P.sgn 2 4 = -1) (v23 : P.sgn 2 5 = 1) (v24 : P.sgn 2 7 = -1) (v25 : P.sgn 3 5 = -1) (v26 : P.sgn 3 7 = 1) (v27 : P.sgn 4 6 = -1) (v28 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause566 P h v8 hp v12 v19 v20
  · exact clause684 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v13 v14 v15 v16 v17 v18 v19 v21 v22 v23 v24 v25 v26 v27 v28

private theorem clause699 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause567 P h v2 hp v3 v5 v6
  · exact clause481 P h v0 v1 hp v4 v7

private theorem clause701 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 5 0 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause567 P h v4 hp v6 v8 v9
  · exact clause672 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11

private theorem clause703 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 0 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause567 P h v3 hp v5 v7 v8
  · exact clause674 P h v0 v1 v2 v3 hp v4 v6 v7

private theorem clause704 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause567 P h v2 hp v4 v6 v7
  · exact clause676 P h v0 v1 v2 hp v3 v5 v6

private theorem clause706 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause658 P h v0 hp v2 v3 v4 v5
  · exact clause21 P h hp v1 v2

private theorem clause707 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause658 P h v2 hp v3 v5 v6 v7
  · exact clause481 P h v0 v1 hp v4 v8

private theorem clause709 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause658 P h v1 hp v3 v5 v6 v7
  · exact clause661 P h v0 v1 hp v2 v4 v7 v8 v9

private theorem clause710 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause658 P h v3 hp v5 v6 v7 v8
  · exact clause662 P h v0 v1 v2 v3 hp v4 v8

private theorem clause712 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 0 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause658 P h v3 hp v5 v7 v8 v9
  · exact clause664 P h v0 v1 v2 v3 hp v4 v6 v8 v9 v10

private theorem clause713 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause34 P h hp v0 v1
  · exact clause444 P h hp v1 v2 v3 v4

private theorem clause714 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause34 P h hp v0 v1
  · exact clause450 P h hp v1 v2 v3 v4 v5

private theorem clause716 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause547 P h hp v0 v1 v2 v3 v4 v5
  · exact clause33 P h hp v0 v1

private theorem clause717 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause548 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause33 P h hp v0 v1

private theorem clause718 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause549 P h v0 hp v1 v3 v4 v5 v6 v7
  · exact clause33 P h hp v1 v2

private theorem clause719 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause550 P h v0 hp v1 v3 v4 v5 v6 v7 v8
  · exact clause33 P h hp v1 v2

private theorem clause720 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) : False := by
  cases hp : P.lt 7 0 1
  · exact clause551 P h v0 hp v1 v3 v4 v5
  · exact clause33 P h hp v1 v2

private theorem clause723 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause552 P h v0 hp v1 v3 v4 v5 v7
  · exact clause444 P h hp v2 v4 v5 v6

private theorem clause727 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause554 P h v0 hp v1 v3 v4 v5 v6
  · exact clause33 P h hp v1 v2

private theorem clause729 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause555 P h v0 hp v1 v3 v4 v5 v6 v7 v8
  · exact clause33 P h hp v1 v2

private theorem clause730 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause556 P h v0 hp v1 v3 v4 v5 v6 v7
  · exact clause33 P h hp v1 v2

private theorem clause734 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 8 0 1 = true) (v6 : P.lt 8 0 2 = true) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause558 P h v0 v1 hp v2 v4 v5 v6 v8 v9 v10
  · exact clause444 P h hp v3 v5 v6 v7

private theorem clause736 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 7 0 3 = true) (v13 : P.lt 8 0 1 = true) (v14 : P.lt 8 0 2 = false) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 0 7 = 1) (v17 : P.sgn 2 8 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause681 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v12 v13 v14 v15 v17 v18 v19 v20 v21
  · exact clause450 P h hp v11 v13 v14 v16 v17

private theorem clause738 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 7 0 3 = false) (v13 : P.lt 8 0 1 = true) (v14 : P.lt 8 0 2 = false) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 0 7 = 1) (v17 : P.sgn 2 8 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 4 6 = -1) (v22 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause683 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v12 v13 v14 v15 v17 v18 v19 v20 v21 v22
  · exact clause450 P h hp v11 v13 v14 v16 v17

private theorem clause740 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 5 1 2 = false) (v12 : P.lt 5 0 2 = false) (v13 : P.lt 5 2 3 = true) (v14 : P.lt 7 1 2 = true) (v15 : P.lt 7 0 2 = true) (v16 : P.lt 7 0 3 = true) (v17 : P.lt 8 0 1 = true) (v18 : P.lt 8 0 2 = false) (v19 : P.sgn 0 4 = 1) (v20 : P.sgn 0 5 = -1) (v21 : P.sgn 0 7 = 1) (v22 : P.sgn 2 8 = 1) (v23 : P.sgn 2 4 = -1) (v24 : P.sgn 2 5 = 1) (v25 : P.sgn 2 7 = -1) (v26 : P.sgn 3 5 = -1) (v27 : P.sgn 4 6 = -1) (v28 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause697 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14 v16 v17 v18 v19 v20 v22 v23 v24 v25 v26 v27 v28
  · exact clause450 P h hp v15 v17 v18 v21 v22

private theorem clause742 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 4 8 = true) (v5 : P.lt 2 7 8 = false) (v6 : P.lt 3 1 5 = true) (v7 : P.lt 3 1 7 = false) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 4 2 6 = true) (v10 : P.lt 4 2 7 = true) (v11 : P.lt 5 1 2 = false) (v12 : P.lt 5 0 2 = false) (v13 : P.lt 5 2 3 = true) (v14 : P.lt 7 1 2 = true) (v15 : P.lt 7 0 2 = true) (v16 : P.lt 7 0 3 = false) (v17 : P.lt 8 0 1 = true) (v18 : P.lt 8 0 2 = false) (v19 : P.sgn 0 4 = 1) (v20 : P.sgn 0 5 = -1) (v21 : P.sgn 0 7 = 1) (v22 : P.sgn 2 8 = 1) (v23 : P.sgn 2 4 = -1) (v24 : P.sgn 2 5 = 1) (v25 : P.sgn 2 7 = -1) (v26 : P.sgn 3 5 = -1) (v27 : P.sgn 3 7 = 1) (v28 : P.sgn 4 6 = -1) (v29 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause698 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14 v16 v17 v18 v19 v20 v22 v23 v24 v25 v26 v27 v28 v29
  · exact clause450 P h hp v15 v17 v18 v21 v22

private theorem clause743 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v2 v3 hp
  · exact clause8 P h v0 v1 hp

private theorem clause744 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 3 8 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v2 v3 hp
  · exact clause407 P h v0 hp v1 v2 v4

private theorem clause745 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v6 v7 hp
  · exact clause501 P h v0 hp v1 v2 v3 v4 v5 v6 v8 v9 v10 v11

private theorem clause746 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 3 8 = true) (v2 : P.lt 8 2 6 = false) (v3 : P.lt 8 5 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v4 v5 hp
  · exact clause502 P h v0 hp v1 v2 v3 v4 v6

private theorem clause747 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 5 3 8 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 8 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v6 v7 hp
  · exact clause503 P h v0 hp v1 v2 v3 v4 v5 v6 v8 v9 v10

private theorem clause748 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.lt 8 5 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v6 v7 hp
  · exact clause506 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause751 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v6 v7 hp
  · exact clause523 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause752 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v3 v4 hp
  · exact clause526 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause753 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v4 v5 hp
  · exact clause528 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause754 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 6 4 8 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.lt 8 5 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 5 8 = 1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v8 v9 hp
  · exact clause615 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v10 v11

private theorem clause755 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.lt 8 5 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 5 8 = 1) (v12 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v7 v8 hp
  · exact clause616 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12

private theorem clause764 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 4 2 7 = true) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.lt 7 0 3 = true) (v12 : P.lt 8 0 1 = true) (v13 : P.lt 8 0 2 = false) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 7 = 1) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v16 v17 hp
  · exact clause736 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause766 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 4 2 7 = true) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.lt 7 0 3 = false) (v12 : P.lt 8 0 1 = true) (v13 : P.lt 8 0 2 = false) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 7 = 1) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v16 v17 hp
  · exact clause738 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause768 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 5 = true) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 5 1 2 = false) (v11 : P.lt 5 0 2 = false) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 2 = true) (v15 : P.lt 7 0 3 = true) (v16 : P.lt 8 0 1 = true) (v17 : P.lt 8 0 2 = false) (v18 : P.sgn 0 4 = 1) (v19 : P.sgn 0 5 = -1) (v20 : P.sgn 0 7 = 1) (v21 : P.sgn 2 8 = 1) (v22 : P.sgn 2 4 = -1) (v23 : P.sgn 2 5 = 1) (v24 : P.sgn 2 7 = -1) (v25 : P.sgn 3 5 = -1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v21 v22 hp
  · exact clause740 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27

private theorem clause770 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 5 = true) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 5 1 2 = false) (v11 : P.lt 5 0 2 = false) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 2 = true) (v15 : P.lt 7 0 3 = false) (v16 : P.lt 8 0 1 = true) (v17 : P.lt 8 0 2 = false) (v18 : P.sgn 0 4 = 1) (v19 : P.sgn 0 5 = -1) (v20 : P.sgn 0 7 = 1) (v21 : P.sgn 2 8 = 1) (v22 : P.sgn 2 4 = -1) (v23 : P.sgn 2 5 = 1) (v24 : P.sgn 2 7 = -1) (v25 : P.sgn 3 5 = -1) (v26 : P.sgn 3 7 = 1) (v27 : P.sgn 4 6 = -1) (v28 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause73 P h v21 v22 hp
  · exact clause742 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28

private theorem clause782 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 7 3 4 = false) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 2 8 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 2 4 8
  · exact clause538 P h hp v3 v8 v10 v11 v14 v15
  · exact clause527 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13 v14 v15

private theorem clause787 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause85 P h v1 v2 v0 hp v5 v6
  · exact clause100 P h v2 v4 hp v3 v6 v7

private theorem clause788 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause85 P h v1 v2 v0 hp v5 v6
  · exact clause101 P h v2 v4 hp v3 v6 v7

private theorem clause789 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause85 P h v1 v2 v0 hp v5 v6
  · exact clause103 P h v2 v4 hp v3 v6 v7

private theorem clause790 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause86 P h v1 v2 v0 hp v5 v6
  · exact clause94 P h v2 v4 hp v3 v6 v7

private theorem clause791 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause86 P h v1 v2 v0 hp v5 v6
  · exact clause95 P h v2 v4 hp v3 v6 v7

private theorem clause792 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause86 P h v1 v2 v0 hp v5 v6
  · exact clause97 P h v2 v4 hp v3 v6 v7

private theorem clause793 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause89 P h v1 v2 v0 hp v5 v6
  · exact clause100 P h v2 v4 hp v3 v6 v7

private theorem clause794 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause89 P h v1 v2 v0 hp v5 v6
  · exact clause101 P h v2 v4 hp v3 v6 v7

private theorem clause795 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause89 P h v1 v2 v0 hp v5 v6
  · exact clause103 P h v2 v4 hp v3 v6 v7

private theorem clause796 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause91 P h v1 v2 v0 hp v5 v6
  · exact clause100 P h v2 v4 hp v3 v6 v7

private theorem clause797 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause91 P h v1 v2 v0 hp v5 v6
  · exact clause101 P h v2 v4 hp v3 v6 v7

private theorem clause798 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause91 P h v1 v2 v0 hp v5 v6
  · exact clause103 P h v2 v4 hp v3 v6 v7

private theorem clause799 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause92 P h v2 v4 hp v3 v6 v7
  · exact clause84 P h v1 v2 v0 hp v5 v6

private theorem clause800 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause92 P h v2 v4 hp v3 v6 v7
  · exact clause87 P h v1 v2 v0 hp v5 v6

private theorem clause801 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause92 P h v2 v4 hp v3 v6 v7
  · exact clause88 P h v1 v2 v0 hp v5 v6

private theorem clause802 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause93 P h v2 v4 hp v3 v6 v7
  · exact clause84 P h v1 v2 v0 hp v5 v6

private theorem clause803 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause93 P h v2 v4 hp v3 v6 v7
  · exact clause87 P h v1 v2 v0 hp v5 v6

private theorem clause804 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause93 P h v2 v4 hp v3 v6 v7
  · exact clause88 P h v1 v2 v0 hp v5 v6

private theorem clause805 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause96 P h v2 v4 hp v3 v6 v7
  · exact clause84 P h v1 v2 v0 hp v5 v6

private theorem clause806 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause96 P h v2 v4 hp v3 v6 v7
  · exact clause87 P h v1 v2 v0 hp v5 v6

private theorem clause807 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause96 P h v2 v4 hp v3 v6 v7
  · exact clause88 P h v1 v2 v0 hp v5 v6

private theorem clause808 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause98 P h v2 v4 hp v3 v6 v7
  · exact clause90 P h v1 v2 v0 hp v5 v6

private theorem clause809 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause99 P h v2 v4 hp v3 v6 v7
  · exact clause90 P h v1 v2 v0 hp v5 v6

private theorem clause810 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause102 P h v2 v4 hp v3 v6 v7
  · exact clause90 P h v1 v2 v0 hp v5 v6

private theorem clause811 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 8 5 6 = true) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause31 P h v1 hp v2
  · exact clause283 P h hp v0 v4 v5 v3

private theorem clause818 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 6 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause31 P h v0 hp v1
  · exact clause437 P h hp v2 v3 v4 v5

private theorem clause821 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 4 6 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause177 P h v2 hp v4 v5
  · exact clause433 P h v0 v1 hp v3 v4 v5 v6

private theorem clause822 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause177 P h v0 hp v1 v2
  · exact clause434 P h hp v0 v1 v2 v3

private theorem clause824 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 5 7 = 1) (v5 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause227 P h v1 v5 v2 hp
  · exact clause437 P h hp v0 v2 v3 v4

private theorem clause825 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.lt 8 5 6 = true) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 5 8 = 1) (v4 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause248 P h v1 v2 v4 hp
  · exact clause283 P h hp v0 v3 v4 v1

private theorem clause827 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.lt 8 5 6 = true) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 5 7 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause248 P h v1 v2 v5 hp
  · exact clause437 P h hp v0 v2 v3 v4

private theorem clause829 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 6 = -1) (v4 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause426 P h v0 v1 hp v2 v3 v4
  · exact clause429 P h v0 v1 hp v3 v4

private theorem clause831 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause427 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause430 P h v0 v1 hp v3 v4 v5 v6

private theorem clause832 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause428 P h hp v0 v1 v2 v3
  · exact clause431 P h hp v0 v1 v2 v3

private theorem clause833 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 7 8 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 8 5 6 = true) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause601 P h v0 v2 hp v4 v6
  · exact clause283 P h hp v1 v5 v6 v3

private theorem clause837 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 5 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause603 P h v0 v1 v3 v4 hp v6 v8
  · exact clause283 P h hp v2 v7 v8 v5

private theorem clause842 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 2 8 = true) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 5 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause606 P h v0 v1 v3 v4 hp v6 v8
  · exact clause283 P h hp v2 v7 v8 v5

private theorem clause847 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 5 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause609 P h v0 v1 v3 hp v5 v7
  · exact clause283 P h hp v2 v6 v7 v4

private theorem clause855 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 5 7 8 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.lt 8 5 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 5 8 = 1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 4 8
  · exact clause754 P h v0 v1 v2 v4 v5 hp v6 v7 v8 v9 v10 v11
  · exact clause283 P h hp v3 v10 v11 v7

private theorem clause867 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause790 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause808 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause868 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause791 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause809 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause869 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause792 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause810 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause870 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause799 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause787 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause871 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause800 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause793 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause872 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause801 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause796 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause873 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause802 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause788 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause874 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause803 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause794 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause875 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause804 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause797 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause876 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause805 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause789 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause877 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause806 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause795 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause878 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause807 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause798 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause879 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause23 P h v0 v1 hp
  · exact clause181 P h v2 v4 hp v3 v0 v1

private theorem clause880 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause23 P h v0 v1 hp
  · exact clause189 P h v2 v4 hp v3

private theorem clause881 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause54 P h hp v2 v3
  · exact clause24 P h v0 v1 hp

private theorem clause882 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause54 P h hp v1 v2
  · exact clause187 P h v2 v4 hp v3 v0

private theorem clause883 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause54 P h hp v2 v3
  · exact clause188 P h v3 v5 hp v4 v0 v1

private theorem clause884 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause54 P h hp v0 v1
  · exact clause189 P h v1 v3 hp v2

private theorem clause885 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause186 P h v2 v4 hp v3 v0 v1
  · exact clause24 P h v0 v1 hp

private theorem clause886 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause456 P h v0 v1 hp v4
  · exact clause24 P h v2 v3 hp

private theorem clause888 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause456 P h v0 v1 hp v6
  · exact clause188 P h v4 v6 hp v5 v2 v3

private theorem clause891 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause456 P h v0 v1 hp v9
  · exact clause712 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9

private theorem clause894 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause690 P h v0 v1 v2 v3 v4 v5 hp v6 v7
  · exact clause691 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9

private theorem clause897 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 5 2 3 = true) (v12 : P.lt 6 2 3 = true) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 6 = 1) (v20 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause692 P h v0 v4 v7 v9 v10 hp v13 v14
  · exact clause694 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause899 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause699 P h v0 v1 v2 v3 hp v5 v6 v8
  · exact clause188 P h v6 v8 hp v7 v3 v4

private theorem clause901 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 5 2 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause701 P h v0 v1 v2 v3 v4 v5 v6 hp v8 v9 v10 v11
  · exact clause188 P h v9 v11 hp v10 v6 v7

private theorem clause902 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause703 P h v0 v1 v2 v3 v4 v5 hp v7 v8
  · exact clause188 P h v8 v10 hp v9 v5 v6

private theorem clause904 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause704 P h v0 v1 v2 v3 v4 hp v6 v7
  · exact clause188 P h v7 v9 hp v8 v4 v5

private theorem clause908 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause707 P h v0 v1 v2 v3 hp v5 v6 v7 v8
  · exact clause24 P h v3 v4 hp

private theorem clause911 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause249 P h v3 v5 hp v4 v0
  · exact clause445 P h hp v1 v2 v3

private theorem clause912 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause252 P h v2 v4 hp v3 v0 v1
  · exact clause36 P h v0 v1 hp

private theorem clause916 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause447 P h hp v1 v2 v3 v4 v5 v8
  · exact clause253 P h v5 v7 hp v6 v0

private theorem clause918 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause447 P h hp v3 v4 v5 v6 v7 v9
  · exact clause723 P h v0 v1 v2 hp v4 v5 v7 v8

private theorem clause919 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause718 P h v0 v1 v2 hp v4 v5 v6 v7
  · exact clause36 P h v2 v3 hp

private theorem clause923 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause719 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause445 P h hp v3 v4 v5

private theorem clause925 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause729 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause720 P h v0 v1 v2 hp v3 v4

private theorem clause929 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 4 2 7 = true) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.lt 8 0 1 = true) (v12 : P.lt 8 0 2 = false) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 7 = 1) (v15 : P.sgn 2 8 = 1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause766 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20
  · exact clause764 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v19 v20

private theorem clause933 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 5 = true) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 5 1 2 = false) (v11 : P.lt 5 0 2 = false) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 2 = true) (v15 : P.lt 8 0 1 = true) (v16 : P.lt 8 0 2 = false) (v17 : P.sgn 0 4 = 1) (v18 : P.sgn 0 5 = -1) (v19 : P.sgn 0 7 = 1) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 3 7 = 1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause770 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
  · exact clause768 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v26 v27

private theorem clause935 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause714 P h v0 v1 v3 v4 hp v5
  · exact clause250 P h hp v7 v6 v2

private theorem clause936 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause912 P h v0 v1 hp v2 v3
  · exact clause250 P h hp v3 v2 v1

private theorem clause938 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 4 2 7 = true) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.lt 7 2 3 = false) (v12 : P.lt 8 0 1 = true) (v13 : P.lt 8 0 2 = false) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 2 8 = 1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause929 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 hp v15 v16 v17 v18 v19 v20
  · exact clause250 P h hp v18 v17 v11

private theorem clause939 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 5 = true) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 5 1 2 = false) (v11 : P.lt 5 0 2 = false) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 2 = true) (v15 : P.lt 7 2 3 = false) (v16 : P.lt 8 0 1 = true) (v17 : P.lt 8 0 2 = false) (v18 : P.sgn 0 4 = 1) (v19 : P.sgn 0 5 = -1) (v20 : P.sgn 2 8 = 1) (v21 : P.sgn 2 4 = -1) (v22 : P.sgn 2 5 = 1) (v23 : P.sgn 2 7 = -1) (v24 : P.sgn 3 5 = -1) (v25 : P.sgn 3 7 = 1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause933 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v16 v17 v18 v19 hp v20 v21 v22 v23 v24 v25 v26 v27
  · exact clause250 P h hp v25 v23 v15

private theorem clause940 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause713 P h v0 v1 v2 v3 hp
  · exact clause251 P h hp v5 v4 v1

private theorem clause941 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause714 P h v0 v1 v2 v3 hp v4
  · exact clause251 P h hp v6 v5 v1

private theorem clause945 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause717 P h v0 v1 v3 v4 hp v6 v7
  · exact clause448 P h v2 v3 v4 v5 hp v8 v9

private theorem clause947 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.lt 8 0 1 = true) (v7 : P.lt 8 0 2 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause734 P h v0 v1 v2 v3 v4 v6 v7 hp v9 v10 v11
  · exact clause448 P h v5 v6 v7 v8 hp v11 v12

private theorem clause949 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause916 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause448 P h v1 v2 v3 v4 hp v6 v7

private theorem clause951 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause918 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v9
  · exact clause448 P h v3 v4 v5 v6 hp v8 v9

private theorem clause952 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause713 P h v0 v1 v2 v3 hp
  · exact clause911 P h v1 v2 v3 hp v4 v5

private theorem clause953 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause716 P h v1 v2 v4 v5 hp v6
  · exact clause919 P h v0 v1 v2 v3 v4 v5 hp v7

private theorem clause954 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause717 P h v1 v2 v3 v4 hp v5 v6
  · exact clause923 P h v0 v1 v2 v3 v4 hp v5 v7

private theorem clause955 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause716 P h v1 v2 v3 v4 hp v6
  · exact clause925 P h v0 v1 v2 v3 v4 hp v5 v7

private theorem clause956 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause440 P h hp v0 v1
  · exact clause540 P h hp v0 v1

private theorem clause957 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v2 v3
  · exact clause541 P h v0 v1 hp v2 v3 v4

private theorem clause958 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v2 v3
  · exact clause544 P h v0 v1 hp v2 v3 v4

private theorem clause960 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v4 v5
  · exact clause730 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause963 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v3 v4
  · exact clause935 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause964 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 4 2 7 = true) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.lt 7 2 3 = false) (v12 : P.lt 8 0 2 = false) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 2 8 = 1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 4 6 = -1) (v19 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v12 v14
  · exact clause938 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14 v15 v16 v17 v18 v19

private theorem clause965 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 2 4 5 = true) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 2 7 8 = false) (v5 : P.lt 3 1 5 = true) (v6 : P.lt 3 1 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 4 2 6 = true) (v9 : P.lt 4 2 7 = true) (v10 : P.lt 5 1 2 = false) (v11 : P.lt 5 0 2 = false) (v12 : P.lt 5 2 3 = true) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 2 = true) (v15 : P.lt 7 2 3 = false) (v16 : P.lt 8 0 2 = false) (v17 : P.sgn 0 4 = 1) (v18 : P.sgn 0 5 = -1) (v19 : P.sgn 2 8 = 1) (v20 : P.sgn 2 4 = -1) (v21 : P.sgn 2 5 = 1) (v22 : P.sgn 2 7 = -1) (v23 : P.sgn 3 5 = -1) (v24 : P.sgn 3 7 = 1) (v25 : P.sgn 4 6 = -1) (v26 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v16 v19
  · exact clause939 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26

private theorem clause966 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v2 v3
  · exact clause941 P h v0 v1 hp v2 v3 v4 v5

private theorem clause967 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v4 v5
  · exact clause953 P h v0 v1 v2 v3 hp v4 v6 v7

private theorem clause968 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause441 P h hp v3 v4
  · exact clause955 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause969 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 2 8 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause539 P h hp v4 v5
  · exact clause727 P h v0 v1 v2 v3 hp v4 v5

private theorem clause970 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause539 P h hp v2 v3
  · exact clause940 P h v0 v1 hp v2 v4 v5

private theorem clause972 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause539 P h hp v3 v5
  · exact clause945 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause973 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 7 3 4 = false) (v6 : P.lt 8 0 2 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause539 P h hp v6 v8
  · exact clause947 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11

private theorem clause975 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause539 P h hp v2 v4
  · exact clause949 P h v0 v1 hp v2 v3 v5 v6 v7

private theorem clause977 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause539 P h hp v4 v6
  · exact clause951 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause978 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause539 P h hp v2 v3
  · exact clause952 P h v0 v1 hp v2 v4 v5

private theorem clause979 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 1
  · exact clause539 P h hp v3 v4
  · exact clause954 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause986 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause710 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause891 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause991 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 7 8 = false) (v4 : P.lt 3 1 5 = false) (v5 : P.lt 3 1 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 4 2 7 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = true) (v13 : P.lt 7 2 3 = false) (v14 : P.lt 8 0 2 = false) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 0 5 = -1) (v17 : P.sgn 2 8 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 7 = -1) (v21 : P.sgn 3 5 = -1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 4 6 = -1) (v24 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause894 P h v0 hp v4 v6 v9 v10 v15 v16 v19 v21
  · exact clause964 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v11 v12 v13 v14 v15 v17 v18 v20 v22 v23 v24

private theorem clause992 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 3 1 5 = true) (v4 : P.lt 3 1 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 5 2 3 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 0 5 = -1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 6 = 1) (v17 : P.sgn 3 5 = -1) (v18 : P.sgn 3 6 = 1) (v19 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause897 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
  · exact clause687 P h hp v3 v6 v8 v9 v10 v12 v13 v15 v17

private theorem clause993 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause899 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause888 P h v0 hp v2 v3 v5 v6 v7

private theorem clause995 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause902 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause901 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause998 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause908 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause886 P h v0 hp v2 v3 v7

private theorem clause1000 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 2 4 5 = true) (v2 : P.lt 2 4 6 = true) (v3 : P.lt 2 7 8 = false) (v4 : P.lt 3 1 5 = true) (v5 : P.lt 3 1 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = true) (v8 : P.lt 4 2 7 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 5 2 3 = true) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 2 = true) (v14 : P.lt 7 2 3 = false) (v15 : P.lt 8 0 2 = false) (v16 : P.sgn 0 4 = 1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 2 8 = 1) (v19 : P.sgn 2 4 = -1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 7 = -1) (v22 : P.sgn 3 5 = -1) (v23 : P.sgn 3 7 = 1) (v24 : P.sgn 4 6 = -1) (v25 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause965 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25
  · exact clause687 P h hp v4 v6 v9 v10 v11 v16 v17 v20 v22

private theorem clause1003 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause659 P h hp v1 v6
  · exact clause986 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause1004 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause659 P h hp v0 v5
  · exact clause998 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause1008 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause904 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause993 P h hp v1 v3 v4 v5 v6 v7 v8

private theorem clause1014 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 1 5 = false) (v4 : P.lt 3 1 7 = false) (v5 : P.lt 4 0 2 = true) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 2 7 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 7 2 3 = false) (v13 : P.lt 8 0 2 = false) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 3 5 = -1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 4 6 = -1) (v23 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause991 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
  · exact clause669 P h hp v5 v14 v17

private theorem clause1015 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 3 1 7 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 4 0 2 = true) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 2 3 = true) (v10 : P.lt 6 2 3 = true) (v11 : P.sgn 0 4 = 1) (v12 : P.sgn 0 5 = -1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = 1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause992 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
  · exact clause669 P h hp v5 v11 v13

private theorem clause1017 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 3 1 5 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause995 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause993 P h hp v2 v4 v5 v6 v7 v8 v9

private theorem clause1021 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 1 5 = true) (v4 : P.lt 3 1 7 = false) (v5 : P.lt 4 0 2 = true) (v6 : P.lt 4 2 6 = true) (v7 : P.lt 4 2 7 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 5 2 3 = true) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = true) (v13 : P.lt 7 2 3 = false) (v14 : P.lt 8 0 2 = false) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 0 5 = -1) (v17 : P.sgn 2 8 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 7 = -1) (v21 : P.sgn 3 5 = -1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 4 6 = -1) (v24 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause1000 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
  · exact clause669 P h hp v5 v15 v18

private theorem clause1053 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 1 2 = false) (v7 : P.lt 5 0 2 = false) (v8 : P.lt 5 2 3 = true) (v9 : P.lt 5 3 8 = false) (v10 : P.lt 5 7 8 = true) (v11 : P.lt 6 2 3 = true) (v12 : P.lt 7 4 5 = true) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 6 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 5 8 = 1) (v22 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause640 P h hp v2 v3 v9 v10 v12 v18 v21 v22
  · exact clause1015 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v11 v13 v14 v15 v16 v17 v18 v19 v20

private theorem clause1063 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause709 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause1003 P h hp v0 v1 v2 v4 v5 v6 v8

private theorem clause1067 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 2 3 = true) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 7 2 3 = false) (v13 : P.lt 8 0 2 = false) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 3 5 = -1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 4 6 = -1) (v23 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause1014 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
  · exact clause1021 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23

private theorem clause1068 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause1017 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause1008 P h hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause1071 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause123 P h v2 hp v4 v3 v5 v6 v0 v7 v1
  · exact clause129 P h hp v5 v7

private theorem clause1072 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause124 P h v1 hp v3 v2 v4 v5 v6 v0
  · exact clause129 P h hp v4 v6

private theorem clause1073 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 6 3 4 = true) (v9 : P.lt 7 3 4 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 2 8 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause127 P h hp v11 v15 v1
  · exact clause536 P h v0 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v12 v13 v14 v15 v16 v17

private theorem clause1074 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause127 P h hp v7 v8 v0
  · exact clause973 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10

private theorem clause1075 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 8 2 6 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause128 P h hp v3 v5 v0
  · exact clause125 P h v1 hp v2 v3 v4 v5

private theorem clause1076 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause128 P h hp v4 v6 v0
  · exact clause126 P h v1 hp v3 v2 v4 v5 v6

private theorem clause1079 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause262 P h v0 v2 v3 hp
  · exact clause129 P h hp v1 v2

private theorem clause1080 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 6 3 4 = true) (v9 : P.lt 7 3 4 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 7 = -1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause262 P h v1 v14 v15 hp
  · exact clause536 P h v0 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14 v16 v17

private theorem clause1082 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause263 P h v0 v1 v2 hp
  · exact clause264 P h v0 v1 v2 hp

private theorem clause1085 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause265 P h v0 v2 v3 hp
  · exact clause130 P h hp v1 v2 v0

private theorem clause1091 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 3 4 = true) (v9 : P.lt 8 0 2 = true) (v10 : P.sgn 2 8 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause535 P h v0 v2 v3 v4 v5 hp v8 v11 v12 v13 v14 v15
  · exact clause969 P h v1 v6 v7 hp v9 v10

private theorem clause1093 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 3 4 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause537 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause536 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v15 v16

private theorem clause1094 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause753 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause129 P h hp v3 v5

private theorem clause1095 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause936 P h v0 hp v2 v3
  · exact clause129 P h hp v1 v2

private theorem clause1098 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause963 P h v0 v1 hp v2 v3 v4 v5
  · exact clause129 P h hp v3 v4

private theorem clause1102 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause967 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause960 P h v0 v1 v2 hp v3 v4 v6

private theorem clause1104 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 2 3 = true) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 8 0 2 = false) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 5 = -1) (v15 : P.sgn 2 8 = 1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 4 6 = -1) (v22 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1067 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22
  · exact clause129 P h hp v15 v18

private theorem clause1106 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v2
  · exact clause542 P h v0 v1 hp v2 v3

private theorem clause1107 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v2
  · exact clause543 P h v0 v1 hp v2 v3

private theorem clause1108 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v2
  · exact clause545 P h v0 v1 hp v2 v3

private theorem clause1109 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v2
  · exact clause546 P h v0 v1 hp v2 v3

private theorem clause1110 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v2
  · exact clause970 P h v0 v1 hp v2 v3 v4

private theorem clause1112 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v4
  · exact clause972 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause1113 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v3
  · exact clause975 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause1115 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v5
  · exact clause977 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause1116 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v2
  · exact clause978 P h v0 v1 hp v2 v3 v4

private theorem clause1117 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v3
  · exact clause979 P h v0 v1 v2 hp v3 v4 v5

private theorem clause1118 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v6
  · exact clause1074 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9

private theorem clause1120 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 3 4 = true) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause956 P h hp v9
  · exact clause1091 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14

private theorem clause1121 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause957 P h v0 v1 hp v2 v3
  · exact clause453 P h hp v2

private theorem clause1122 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause958 P h v0 v1 hp v2 v3
  · exact clause453 P h hp v2

private theorem clause1123 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause966 P h v0 v1 hp v2 v3 v4
  · exact clause453 P h hp v2

private theorem clause1124 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause968 P h v0 v1 v2 hp v3 v4 v5
  · exact clause453 P h hp v3

private theorem clause1126 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1098 P h v0 v1 hp v2 v3 v4
  · exact clause453 P h hp v2

private theorem clause1127 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1102 P h v0 v1 v2 hp v3 v4 v5
  · exact clause453 P h hp v3

private theorem clause1129 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 2 3 = true) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 0 5 = -1) (v14 : P.sgn 2 8 = 1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 8 0 2
  · exact clause1104 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
  · exact clause453 P h hp v14

private theorem clause1131 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 5 8 = -1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause210 P h v1 hp v2 v3
  · exact clause224 P h hp v3 v2 v0

private theorem clause1137 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause211 P h v1 hp v2 v3
  · exact clause225 P h hp v3 v2 v0

private theorem clause1151 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 5 8 = -1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause220 P h hp v3 v2 v0
  · exact clause212 P h v1 hp v2 v3

private theorem clause1154 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v3 v2
  · exact clause213 P h v1 hp v2 v3 v0

private theorem clause1155 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v2 v1
  · exact clause284 P h v0 v1 v3 hp

private theorem clause1156 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v8 v7
  · exact clause650 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause1158 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v8 v7
  · exact clause653 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause1159 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 5 8 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v11 v10
  · exact clause748 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10

private theorem clause1161 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 5 8 = 1) (v11 : P.sgn 5 7 = -1) (v12 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v11 v10
  · exact clause755 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v12

private theorem clause1167 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.sgn 5 8 = 1) (v4 : P.sgn 5 7 = -1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v4 v3
  · exact clause811 P h v0 v1 v2 hp v3 v5

private theorem clause1168 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = -1) (v4 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v3 v2
  · exact clause825 P h v0 hp v1 v2 v4

private theorem clause1170 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 7 8 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 5 7 = -1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v5 v4
  · exact clause833 P h v0 v1 v2 hp v3 v4 v6

private theorem clause1171 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) (v8 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v7 v6
  · exact clause837 P h v0 v1 v2 v3 v4 hp v5 v6 v8

private theorem clause1172 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 2 8 = true) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) (v8 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v7 v6
  · exact clause842 P h v0 v1 v2 v3 v4 hp v5 v6 v8

private theorem clause1173 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v6 v5
  · exact clause847 P h v0 v1 v2 v3 hp v4 v5 v7

private theorem clause1174 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 5 7 8 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 8 = 1) (v10 : P.sgn 5 7 = -1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause221 P h hp v10 v9
  · exact clause855 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v11

private theorem clause1181 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 3 8 = true) (v2 : P.lt 8 2 6 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 5 8 = -1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause222 P h hp v6 v5
  · exact clause746 P h v0 v1 v2 hp v3 v4 v5

private theorem clause1186 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 8 = -1) (v4 : P.sgn 5 7 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause222 P h hp v4 v3
  · exact clause827 P h v0 hp v1 v2 v4 v5

private theorem clause1187 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 8 5 6
  · exact clause223 P h hp v3 v2 v0
  · exact clause214 P h v1 hp v2 v3

private theorem clause1238 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 3 4 = true) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause1117 P h hp v5 v6 v8 v10 v11
  · exact clause1120 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause1254 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause1118 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause1115 P h hp v1 v2 v3 v4 v5 v7 v8

private theorem clause1294 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause1127 P h hp v0 v1 v2 v3 v4
  · exact clause1124 P h hp v0 v1 v2 v3 v4

private theorem clause1304 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 2 3 = true) (v10 : P.lt 5 3 8 = false) (v11 : P.lt 5 7 8 = true) (v12 : P.lt 6 2 3 = true) (v13 : P.lt 7 1 2 = true) (v14 : P.lt 7 0 2 = true) (v15 : P.lt 7 4 5 = true) (v16 : P.sgn 0 4 = 1) (v17 : P.sgn 0 5 = -1) (v18 : P.sgn 2 8 = 1) (v19 : P.sgn 2 4 = -1) (v20 : P.sgn 2 5 = 1) (v21 : P.sgn 2 6 = 1) (v22 : P.sgn 2 7 = -1) (v23 : P.sgn 3 5 = -1) (v24 : P.sgn 3 6 = 1) (v25 : P.sgn 3 7 = 1) (v26 : P.sgn 4 6 = -1) (v27 : P.sgn 4 7 = 1) (v28 : P.sgn 5 8 = 1) (v29 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause1129 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9 v13 v14 v16 v17 v18 v19 v20 v22 v23 v25 v26 v27
  · exact clause1053 P h v0 v1 hp v3 v4 v5 v7 v8 v9 v10 v11 v12 v15 v16 v17 v19 v20 v21 v23 v24 v26 v28 v29

private theorem clause1307 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause30 P h hp v4 v3
  · exact clause119 P h v2 hp v1 v3 v5 v6 v0 v7

private theorem clause1308 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause30 P h hp v4 v3
  · exact clause120 P h v2 hp v1 v5 v6 v0 v7

private theorem clause1309 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause30 P h hp v3 v2
  · exact clause231 P h v0 v1 v4 v5 hp v6 v2

private theorem clause1310 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause30 P h hp v2 v1
  · exact clause234 P h v0 v3 v4 v5 hp v6

private theorem clause1312 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause30 P h hp v4 v2
  · exact clause368 P h v0 v1 hp v3 v5 v6 v7 v8 v9 v10

private theorem clause1313 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause30 P h hp v3 v1
  · exact clause1072 P h v0 hp v2 v4 v5 v6 v7

private theorem clause1314 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause30 P h hp v2 v1
  · exact clause1075 P h v0 hp v3 v4 v5 v6

private theorem clause1315 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause30 P h hp v3 v1
  · exact clause1076 P h v0 hp v2 v4 v5 v6 v7

private theorem clause1317 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause115 P h v4 hp v3 v5 v7 v8 v0 v9 v1
  · exact clause234 P h v2 v6 v9 v10 hp v11

private theorem clause1319 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 2 4 = false) (v7 : P.lt 6 2 8 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause115 P h v5 hp v4 v6 v10 v11 v0 v12 v1
  · exact clause368 P h v2 v3 hp v7 v8 v9 v12 v13 v14 v15

private theorem clause1324 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause116 P h v3 hp v2 v4 v5 v6 v0 v7 v1
  · exact clause233 P h v1 v7 v8 hp v9 v4

private theorem clause1325 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause117 P h v2 hp v1 v5 v6 v0 v7
  · exact clause29 P h hp v4 v3

private theorem clause1326 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause117 P h v3 hp v2 v5 v6 v0 v7
  · exact clause231 P h v1 v2 v7 v8 hp v9 v4

private theorem clause1329 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 5 2 3 = true) (v10 : P.lt 5 3 8 = false) (v11 : P.lt 5 7 8 = true) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 2 = true) (v14 : P.lt 7 4 5 = true) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 0 5 = -1) (v17 : P.sgn 2 8 = 1) (v18 : P.sgn 2 4 = -1) (v19 : P.sgn 2 5 = 1) (v20 : P.sgn 2 6 = 1) (v21 : P.sgn 2 7 = -1) (v22 : P.sgn 3 5 = -1) (v23 : P.sgn 3 6 = 1) (v24 : P.sgn 3 7 = 1) (v25 : P.sgn 4 6 = -1) (v26 : P.sgn 4 7 = 1) (v27 : P.sgn 5 8 = 1) (v28 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause117 P h v9 hp v5 v18 v19 v0 v20
  · exact clause1304 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28

private theorem clause1331 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause118 P h v3 hp v2 v5 v6 v0 v7
  · exact clause234 P h v1 v4 v7 v8 hp v9

private theorem clause1333 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause118 P h v4 hp v3 v8 v9 v0 v10
  · exact clause368 P h v1 v2 hp v5 v6 v7 v10 v11 v12 v13

private theorem clause1334 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 8 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause118 P h v3 hp v2 v7 v8 v0 v9
  · exact clause1072 P h v1 hp v4 v5 v6 v9 v10

private theorem clause1335 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause118 P h v3 hp v2 v6 v7 v0 v8
  · exact clause1075 P h v1 hp v4 v5 v8 v9

private theorem clause1336 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause118 P h v3 hp v2 v7 v8 v0 v9
  · exact clause1076 P h v1 hp v4 v5 v6 v9 v10

private theorem clause1340 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause230 P h v0 v2 v4 v5 hp v6
  · exact clause234 P h v1 v3 v4 v5 hp v7

private theorem clause1342 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause230 P h v0 v3 v7 v9 hp v10
  · exact clause368 P h v1 v2 hp v4 v5 v6 v7 v8 v9 v11

private theorem clause1346 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause232 P h v0 v6 v7 hp v8 v3
  · exact clause114 P h v2 hp v1 v3 v4 v5 v6 v0

private theorem clause1352 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause235 P h v1 v5 v8 v9 hp v10 v4
  · exact clause120 P h v3 hp v2 v6 v7 v0 v8

private theorem clause1353 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause235 P h v1 v5 v6 v7 hp v9 v4
  · exact clause229 P h v0 v2 v6 v7 hp v8 v3

private theorem clause1355 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause235 P h v1 v4 v5 v6 hp v8 v3
  · exact clause233 P h v0 v5 v6 hp v7 v2

private theorem clause1356 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause614 P h v0 v1 v2 hp v4 v6 v7 v8 v9 v10
  · exact clause29 P h hp v5 v3

private theorem clause1358 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 2 8 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause614 P h v1 v2 v3 hp v7 v8 v11 v12 v13 v14
  · exact clause119 P h v5 hp v4 v6 v9 v10 v0 v11

private theorem clause1359 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause614 P h v1 v2 v3 hp v6 v7 v10 v11 v12 v13
  · exact clause120 P h v5 hp v4 v8 v9 v0 v10

private theorem clause1360 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) (v10 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause624 P h v0 v1 hp v3 v4 v6 v7 v8 v9
  · exact clause234 P h v2 v5 v6 v8 hp v10

private theorem clause1362 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause624 P h v0 v1 hp v4 v6 v9 v11 v12 v13
  · exact clause368 P h v2 v3 hp v5 v7 v8 v9 v10 v12 v14

private theorem clause1365 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause624 P h v0 v1 hp v3 v5 v8 v10 v11 v12
  · exact clause1076 P h v2 hp v4 v6 v7 v8 v9

private theorem clause1366 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause625 P h v0 v1 v3 hp v4 v5 v7 v8 v9 v10 v11 v12
  · exact clause234 P h v2 v6 v9 v11 hp v13

private theorem clause1368 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause625 P h v0 v1 v4 hp v5 v7 v10 v11 v12 v14 v15 v16
  · exact clause368 P h v2 v3 hp v6 v8 v9 v12 v13 v15 v17

private theorem clause1370 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause625 P h v0 v1 v3 hp v4 v5 v8 v9 v10 v12 v13 v14
  · exact clause1075 P h v2 hp v6 v7 v10 v11

private theorem clause1371 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause625 P h v0 v1 v3 hp v4 v6 v9 v10 v11 v13 v14 v15
  · exact clause1076 P h v2 hp v5 v7 v8 v11 v12

private theorem clause1372 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause626 P h v0 v1 v3 hp v4 v5 v7 v8 v9 v10
  · exact clause234 P h v2 v6 v7 v9 hp v11

private theorem clause1374 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause626 P h v0 v1 v4 hp v5 v7 v10 v12 v13 v14
  · exact clause368 P h v2 v3 hp v6 v8 v9 v10 v11 v13 v15

private theorem clause1376 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause626 P h v0 v1 v3 hp v4 v5 v8 v10 v11 v12
  · exact clause1075 P h v2 hp v6 v7 v8 v9

private theorem clause1377 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause626 P h v0 v1 v3 hp v4 v6 v9 v11 v12 v13
  · exact clause1076 P h v2 hp v5 v7 v8 v9 v10

private theorem clause1380 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause745 P h v0 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause120 P h v2 hp v1 v7 v8 v0 v9

private theorem clause1381 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause745 P h v0 v3 v4 hp v6 v7 v8 v9 v10 v11 v12 v15
  · exact clause229 P h v1 v2 v11 v13 hp v14 v5

private theorem clause1382 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause745 P h v0 v2 v3 hp v5 v6 v7 v8 v9 v10 v11 v14
  · exact clause233 P h v1 v10 v12 hp v13 v4

private theorem clause1384 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 5 3 8 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 2 8 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause747 P h v0 v2 v3 hp v5 v6 v7 v8 v9 v10 v11
  · exact clause119 P h v2 hp v1 v4 v8 v9 v0 v10

private theorem clause1385 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 5 3 8 = true) (v4 : P.lt 6 2 8 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause747 P h v0 v2 v3 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause120 P h v2 hp v1 v7 v8 v0 v9

private theorem clause1399 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause1071 P h v0 v1 hp v3 v5 v6 v7 v8
  · exact clause29 P h hp v4 v2

private theorem clause1401 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause1071 P h v1 v2 hp v6 v7 v8 v11 v12
  · exact clause119 P h v4 hp v3 v5 v9 v10 v0 v11

private theorem clause1402 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause1071 P h v1 v2 hp v5 v6 v7 v10 v11
  · exact clause120 P h v4 hp v3 v8 v9 v0 v10

private theorem clause1414 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause654 P h v0 hp v1 v4 v5
  · exact clause706 P h v0 hp v1 v2 v3 v4

private theorem clause1415 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause655 P h v0 hp v1 v4 v5
  · exact clause872 P h hp v1 v2 v3 v5 v6 v7

private theorem clause1416 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause655 P h v0 hp v1 v4 v5
  · exact clause875 P h hp v1 v2 v3 v5 v6 v7

private theorem clause1417 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause655 P h v0 hp v1 v4 v5
  · exact clause878 P h hp v1 v2 v3 v5 v6 v7

private theorem clause1418 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause666 P h v0 hp v1 v2 v4 v5
  · exact clause685 P h v0 hp v1 v2 v3

private theorem clause1419 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause867 P h hp v1 v2 v3 v5 v6 v7
  · exact clause656 P h v0 hp v1 v4 v5

private theorem clause1421 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause868 P h hp v1 v2 v3 v5 v6 v7
  · exact clause656 P h v0 hp v1 v4 v5

private theorem clause1423 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause869 P h hp v1 v2 v3 v5 v6 v7
  · exact clause656 P h v0 hp v1 v4 v5

private theorem clause1424 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause869 P h hp v1 v2 v3 v6 v7 v8
  · exact clause668 P h v0 hp v1 v4 v5 v6

private theorem clause1427 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause870 P h hp v1 v2 v3 v7 v8 v9
  · exact clause706 P h v0 hp v1 v4 v5 v6

private theorem clause1428 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause871 P h hp v1 v2 v3 v5 v6 v7
  · exact clause656 P h v0 hp v1 v4 v5

private theorem clause1430 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause873 P h hp v1 v2 v3 v6 v7 v8
  · exact clause667 P h v0 hp v1 v4 v5 v6

private theorem clause1432 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause873 P h hp v1 v2 v3 v7 v8 v9
  · exact clause706 P h v0 hp v1 v4 v5 v6

private theorem clause1433 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause874 P h hp v1 v2 v3 v5 v6 v7
  · exact clause656 P h v0 hp v1 v4 v5

private theorem clause1435 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause876 P h hp v1 v2 v3 v6 v7 v8
  · exact clause667 P h v0 hp v1 v4 v5 v6

private theorem clause1437 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause876 P h hp v1 v2 v3 v7 v8 v9
  · exact clause706 P h v0 hp v1 v4 v5 v6

private theorem clause1438 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause877 P h hp v1 v2 v3 v5 v6 v7
  · exact clause656 P h v0 hp v1 v4 v5

private theorem clause1439 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause877 P h hp v1 v2 v3 v6 v7 v8
  · exact clause668 P h v0 hp v1 v4 v5 v6

private theorem clause1440 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause1063 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause706 P h v0 hp v1 v3 v4 v5

private theorem clause1441 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause1068 P h v0 v1 hp v2 v3 v4 v5 v7 v8
  · exact clause668 P h v1 hp v2 v4 v6 v7

private theorem clause1483 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = true) (v7 : P.lt 5 0 2 = false) (v8 : P.lt 5 2 3 = true) (v9 : P.lt 5 3 8 = false) (v10 : P.lt 5 7 8 = true) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = true) (v13 : P.lt 7 4 5 = true) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = -1) (v16 : P.sgn 2 8 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 6 = 1) (v20 : P.sgn 2 7 = -1) (v21 : P.sgn 3 5 = -1) (v22 : P.sgn 3 6 = 1) (v23 : P.sgn 3 7 = 1) (v24 : P.sgn 4 6 = -1) (v25 : P.sgn 4 7 = 1) (v26 : P.sgn 5 8 = 1) (v27 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause1329 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
  · exact clause667 P h v4 hp v7 v14 v17 v18

private theorem clause1493 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause883 P h v0 v1 v2 hp v3 v4
  · exact clause182 P h hp v4 v3 v1

private theorem clause1494 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause885 P h v0 v1 hp v2 v3
  · exact clause182 P h hp v3 v2 v1

private theorem clause1495 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause1441 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause182 P h hp v7 v6 v3

private theorem clause1496 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause880 P h v0 v1 hp v2 v3
  · exact clause183 P h hp v3 v2 v0

private theorem clause1497 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause884 P h v1 hp v2 v3
  · exact clause183 P h hp v3 v2 v0

private theorem clause1501 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause185 P h hp v3 v2 v1
  · exact clause879 P h v0 v1 hp v2 v3

private theorem clause1502 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause881 P h v1 v2 v3 hp
  · exact clause1004 P h v0 v1 v2 v3 hp v4 v5

private theorem clause1503 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause184 P h hp v5 v4 v1
  · exact clause1414 P h v0 v1 v2 hp v3 v4

private theorem clause1505 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause882 P h v1 v2 hp v4 v5
  · exact clause1414 P h v0 v1 v2 hp v3 v4

private theorem clause1506 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause184 P h hp v5 v4 v1
  · exact clause1418 P h v0 v1 v2 hp v3 v4

private theorem clause1509 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause881 P h v1 v2 v5 hp
  · exact clause1427 P h v0 v1 v3 v4 v5 hp v6 v7 v8 v9

private theorem clause1513 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause881 P h v1 v2 v5 hp
  · exact clause1432 P h v0 v1 v3 v4 v5 hp v6 v7 v8 v9

private theorem clause1517 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause881 P h v1 v2 v5 hp
  · exact clause1437 P h v0 v1 v3 v4 v5 hp v6 v7 v8 v9

private theorem clause1519 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause884 P h v3 hp v5 v6
  · exact clause1440 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause1548 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 4 2 7 = true) (v7 : P.lt 5 0 2 = false) (v8 : P.lt 5 2 3 = true) (v9 : P.lt 5 3 8 = false) (v10 : P.lt 5 7 8 = true) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = true) (v13 : P.lt 7 4 5 = true) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 2 8 = 1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 6 = 1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 3 5 = -1) (v21 : P.sgn 3 6 = 1) (v22 : P.sgn 3 7 = 1) (v23 : P.sgn 4 6 = -1) (v24 : P.sgn 4 7 = 1) (v25 : P.sgn 5 8 = 1) (v26 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause185 P h hp v20 v17 v8
  · exact clause1483 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26

private theorem clause1554 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 7 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause255 P h v6 v7 hp
  · exact clause644 P h v0 v1 v2 hp v3 v4 v5 v6 v8

private theorem clause1555 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause255 P h v4 v6 hp
  · exact clause646 P h v0 hp v1 v2 v3 v4 v5

private theorem clause1558 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 6 3 4 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause255 P h v14 v16 hp
  · exact clause1080 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause1562 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause752 P h v0 v1 hp v2 v3 v4 v6
  · exact clause1094 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause1566 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 6 3 4 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 2 8 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause782 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v9 v10 v11 v12 v13 v14 v17
  · exact clause1093 P h v0 v2 v3 v4 v5 v6 v7 v8 hp v9 v11 v12 v13 v14 v15 v16 v17

private theorem clause1570 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause1112 P h v5 v6 hp v7 v8 v10 v11 v13
  · exact clause1238 P h v0 v1 v2 v3 v4 v5 v6 hp v8 v9 v10 v11 v12 v13

private theorem clause1579 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 2 8 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 4 6 = -1) (v18 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause1113 P h v8 hp v10 v11 v15 v16 v18
  · exact clause1093 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v9 v12 v13 v14 v15 v16 v17 v18

private theorem clause1586 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 4 2 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 5 3 8 = false) (v6 : P.lt 5 7 8 = true) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 6 3 4 = true) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.lt 7 4 5 = true) (v12 : P.sgn 0 4 = -1) (v13 : P.sgn 2 8 = -1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 6 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause1254 P h v1 v9 v10 hp v12 v13 v17 v18 v20
  · exact clause1073 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v11 v13 v14 v15 v16 v17 v19 v20

private theorem clause1590 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 2 3 = true) (v8 : P.lt 5 3 8 = false) (v9 : P.lt 5 7 8 = true) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 7 4 5 = true) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 2 8 = 1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 4 6 = -1) (v23 : P.sgn 4 7 = 1) (v24 : P.sgn 5 8 = 1) (v25 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause829 P h v5 hp v12 v22 v23
  · exact clause1548 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25

private theorem clause1591 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause829 P h v2 hp v8 v14 v15
  · exact clause1558 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause1595 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause829 P h v2 hp v8 v15 v16
  · exact clause1566 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause1597 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 4 5 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause829 P h v1 hp v6 v12 v13
  · exact clause1570 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9 v10 v11 v12 v13

private theorem clause1598 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 5 7 8 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 2 8 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause829 P h v1 hp v8 v16 v17
  · exact clause1579 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17

private theorem clause1600 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 2 8 = -1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 4 6 = -1) (v19 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause829 P h v2 hp v10 v18 v19
  · exact clause1586 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19

private theorem clause1602 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 2 7
  · exact clause1562 P h v1 hp v5 v6 v8 v9 v10
  · exact clause751 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause1604 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = false) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause269 P h v0 hp v2
  · exact clause254 P h v1 hp

private theorem clause1608 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause822 P h v0 v2 hp v3
  · exact clause254 P h v1 hp

private theorem clause1622 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1554 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause254 P h v6 hp

private theorem clause1623 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1555 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause254 P h v4 hp

private theorem clause1624 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1591 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp
  · exact clause254 P h v13 hp

private theorem clause1626 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 7 8 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause269 P h v0 hp v2
  · exact clause268 P h v0 hp v2 v1

private theorem clause1630 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 7 8 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 5 7 = -1) (v7 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause831 P h v0 v2 v3 v4 v5 hp v7
  · exact clause270 P h v1 hp v6 v3

private theorem clause1641 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 2 3 = true) (v8 : P.lt 5 3 8 = false) (v9 : P.lt 5 7 8 = true) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 7 4 5 = true) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 2 8 = 1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 6 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 5 = -1) (v20 : P.sgn 3 6 = 1) (v21 : P.sgn 3 7 = 1) (v22 : P.sgn 4 6 = -1) (v23 : P.sgn 5 8 = 1) (v24 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1590 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 hp v23 v24
  · exact clause270 P h v9 hp v24 v12

private theorem clause1645 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1595 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp
  · exact clause270 P h v5 hp v16 v8

private theorem clause1647 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 7 8 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 4 5 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1597 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause270 P h v2 hp v14 v7

private theorem clause1648 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 5 7 8 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 4 5 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 2 8 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1598 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 hp
  · exact clause270 P h v4 hp v17 v8

private theorem clause1650 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 5 7 8 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.lt 7 4 5 = true) (v11 : P.sgn 0 4 = -1) (v12 : P.sgn 2 8 = -1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 3 7 = 1) (v18 : P.sgn 4 6 = -1) (v19 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1600 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 hp
  · exact clause270 P h v5 hp v19 v10

private theorem clause1652 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 7 8 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 4 5 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause1602 P h v0 v1 v2 v4 v6 v7 v8 v9 v10 v11 hp
  · exact clause270 P h v3 hp v12 v5

private theorem clause1656 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause832 P h v0 v1 hp v2
  · exact clause436 P h v0 v1 hp v2

private theorem clause1658 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 4 6 = 1) (v5 : P.sgn 5 7 = 1) (v6 : P.sgn 6 8 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause821 P h v0 v1 v2 v3 v4 hp v6
  · exact clause438 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause1659 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 6 = 1) (v4 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause822 P h v2 v3 hp v4
  · exact clause818 P h v0 v1 v2 v3 hp v4

private theorem clause1660 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 5 7 = 1) (v4 : P.sgn 6 8 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause822 P h v0 v2 hp v3
  · exact clause824 P h v0 v1 v2 hp v3 v4

private theorem clause1666 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 5 8 = -1) (v3 : P.sgn 5 7 = 1) (v4 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause822 P h v0 v1 hp v3
  · exact clause1186 P h v0 v1 hp v2 v3 v4

private theorem clause1669 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause217 P h v0 v1 v2 hp
  · exact clause1137 P h hp v0 v1 v2

private theorem clause1670 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 5 8 = -1) (v2 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1151 P h hp v0 v1 v2
  · exact clause218 P h v0 v1 v2 hp

private theorem clause1671 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v3 v7 v8
  · exact clause632 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause1673 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v0 v1 v2
  · exact clause1155 P h hp v1 v2 v3

private theorem clause1674 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v3 v7 v8
  · exact clause1156 P h v0 v1 hp v2 v4 v5 v6 v7 v8

private theorem clause1676 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v2 v6 v7
  · exact clause1158 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause1677 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 5 8 = 1) (v4 : P.sgn 5 7 = -1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v2 v3 v4
  · exact clause1167 P h hp v0 v1 v3 v4 v5

private theorem clause1678 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = -1) (v4 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v0 v2 v3
  · exact clause1168 P h hp v1 v2 v3 v4

private theorem clause1679 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 5 7 = -1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v2 v4 v5
  · exact clause1170 P h v0 hp v1 v3 v4 v5 v6

private theorem clause1680 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) (v8 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v4 v6 v7
  · exact clause1171 P h v0 v1 hp v2 v3 v5 v6 v7 v8

private theorem clause1681 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) (v8 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v4 v6 v7
  · exact clause1172 P h v0 v1 hp v2 v3 v5 v6 v7 v8

private theorem clause1682 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v3 v5 v6
  · exact clause1173 P h v0 v1 hp v2 v4 v5 v6 v7

private theorem clause1683 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 4 5 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 8 = 1) (v10 : P.sgn 5 7 = -1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v5 v9 v10
  · exact clause1174 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9 v10 v11

private theorem clause1690 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v2 v5 v6
  · exact clause1630 P h v0 hp v1 v2 v3 v4 v6 v7

private theorem clause1697 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 2 3 = true) (v8 : P.lt 5 3 8 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.lt 7 4 5 = true) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 2 8 = 1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 6 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 3 5 = -1) (v19 : P.sgn 3 6 = 1) (v20 : P.sgn 3 7 = 1) (v21 : P.sgn 4 6 = -1) (v22 : P.sgn 5 8 = 1) (v23 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v11 v22 v23
  · exact clause1641 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23

private theorem clause1699 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 7 4 5 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 8 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v7 v15 v16
  · exact clause1645 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v16

private theorem clause1700 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 4 5 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 8 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v6 v13 v14
  · exact clause1647 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14

private theorem clause1701 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 4 5 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 5 8 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v7 v16 v17
  · exact clause1648 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v17

private theorem clause1703 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.lt 7 4 5 = true) (v10 : P.sgn 0 4 = -1) (v11 : P.sgn 2 8 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 7 = 1) (v17 : P.sgn 4 6 = -1) (v18 : P.sgn 5 8 = 1) (v19 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v9 v18 v19
  · exact clause1650 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v19

private theorem clause1704 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 5 8 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1154 P h hp v4 v11 v12
  · exact clause1652 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v12

private theorem clause1706 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1187 P h hp v0 v1 v2
  · exact clause219 P h v0 v1 v2 hp

private theorem clause1721 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1604 P h hp v5 v6
  · exact clause1622 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause1722 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 7 4 5 = true) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1604 P h hp v12 v14
  · exact clause1624 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause1723 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 5 8 = -1) (v2 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 7 8
  · exact clause1626 P h hp v0 v2
  · exact clause1131 P h hp v0 v1 v2

private theorem clause1728 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 5 8 = -1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause215 P h hp v2 v3
  · exact clause1608 P h hp v0 v1 v3

private theorem clause1731 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 4 6 = -1) (v1 : P.sgn 5 8 = -1) (v2 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause215 P h hp v1 v2
  · exact clause1656 P h hp v0 v2

private theorem clause1732 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 4 6 = 1) (v4 : P.sgn 5 8 = -1) (v5 : P.sgn 5 7 = 1) (v6 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause215 P h hp v4 v5
  · exact clause1658 P h v0 v1 hp v2 v3 v5 v6

private theorem clause1733 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 5 8 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause215 P h hp v3 v4
  · exact clause1659 P h v0 v1 hp v2 v4

private theorem clause1734 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 6 = 1) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 5 8 = -1) (v3 : P.sgn 5 7 = 1) (v4 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause215 P h hp v2 v3
  · exact clause1660 P h hp v0 v1 v3 v4

private theorem clause1739 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 4 6 = 1) (v1 : P.sgn 5 8 = -1) (v2 : P.sgn 5 7 = 1) (v3 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause215 P h hp v1 v2
  · exact clause1666 P h hp v0 v1 v2 v3

private theorem clause1742 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v5 v6
  · exact clause1623 P h v0 hp v1 v2 v3 v4

private theorem clause1744 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v6 v7
  · exact clause1671 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause1745 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 5 8 = 1) (v1 : P.sgn 5 7 = -1) (v2 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v0 v1
  · exact clause1673 P h hp v0 v1 v2

private theorem clause1746 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 3 8 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 5 8 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v6 v7
  · exact clause1674 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause1748 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v5 v6
  · exact clause1676 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause1749 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 5 7 = -1) (v4 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v2 v3
  · exact clause1677 P h v0 v1 hp v2 v3 v4

private theorem clause1750 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 4 6 = 1) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v1 v2
  · exact clause1678 P h hp v0 v1 v2 v3

private theorem clause1751 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 5 8 = 1) (v4 : P.sgn 5 7 = -1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v3 v4
  · exact clause1679 P h v0 v1 hp v2 v3 v4 v5

private theorem clause1752 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v5 v6
  · exact clause1680 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause1753 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) (v7 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v5 v6
  · exact clause1681 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause1754 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 5 7 = -1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v4 v5
  · exact clause1682 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause1755 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 5 3 8 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 5 8 = 1) (v9 : P.sgn 5 7 = -1) (v10 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v8 v9
  · exact clause1683 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10

private theorem clause1760 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 5 7 = -1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v4 v5
  · exact clause1690 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause1767 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 2 3 = true) (v8 : P.lt 5 3 8 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.sgn 0 4 = 1) (v12 : P.sgn 2 8 = 1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 3 5 = -1) (v18 : P.sgn 3 6 = 1) (v19 : P.sgn 3 7 = 1) (v20 : P.sgn 4 6 = -1) (v21 : P.sgn 5 8 = 1) (v22 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v21 v22
  · exact clause1697 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause1769 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 8 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v14 v15
  · exact clause1699 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause1770 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 4 6 = -1) (v12 : P.sgn 5 8 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v12 v13
  · exact clause1700 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause1771 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 5 3 8 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 8 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v15 v16
  · exact clause1701 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause1773 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 2 8 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 5 8 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v17 v18
  · exact clause1703 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14 v15 v16 v17 v18

private theorem clause1774 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 5 8 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v10 v11
  · exact clause1704 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause1776 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 3 8 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v5 v6
  · exact clause1721 P h v0 v1 hp v2 v3 v4 v6

private theorem clause1777 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 5 3 8 = false) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 8 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause216 P h hp v13 v14
  · exact clause1722 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v14

private theorem clause1792 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 5 8 = 1) (v1 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause1669 P h hp v0 v1
  · exact clause1706 P h hp v0 v1

private theorem clause1796 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 5 8 = -1) (v1 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause1723 P h hp v0 v1
  · exact clause1670 P h hp v0 v1

private theorem clause1797 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 8 2 6 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 8 = -1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause192 P h v4 v5 hp
  · exact clause1181 P h v0 hp v1 v2 v3 v5 v6

private theorem clause1800 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 2 8 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause192 P h v10 v11 hp
  · exact clause1384 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v11

private theorem clause1801 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 8 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause192 P h v9 v10 hp
  · exact clause1385 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v10

private theorem clause1807 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 5 8 = 1) (v10 : P.sgn 5 7 = -1) (v11 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1161 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause744 P h v0 hp v5 v6 v9

private theorem clause1816 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1380 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause744 P h v0 hp v5 v6 v10

private theorem clause1817 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1381 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause744 P h v0 hp v7 v8 v14

private theorem clause1818 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1382 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause744 P h v0 hp v6 v7 v13

private theorem clause1821 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1744 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause191 P h v2 v5 hp

private theorem clause1822 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1746 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause191 P h v2 v5 hp

private theorem clause1824 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1748 P h v0 hp v1 v2 v3 v4 v5
  · exact clause191 P h v1 v4 hp

private theorem clause1826 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 5 7 = -1) (v9 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1755 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause744 P h v0 hp v5 v6 v7

private theorem clause1838 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 2 3 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 2 8 = 1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 5 8 = 1) (v21 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1767 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
  · exact clause191 P h v16 v20 hp

private theorem clause1839 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 8 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1769 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15
  · exact clause191 P h v11 v14 hp

private theorem clause1840 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 8 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1771 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v13 v14 v15 v16
  · exact clause191 P h v12 v15 hp

private theorem clause1842 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 5 8 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1773 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15 v16 v17 v18
  · exact clause191 P h v14 v17 hp

private theorem clause1843 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1776 P h v0 hp v1 v2 v3 v4 v5
  · exact clause191 P h v1 v4 hp

private theorem clause1844 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 8 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 8
  · exact clause1777 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v11 v12 v13 v14
  · exact clause191 P h v10 v13 hp

private theorem clause1845 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v10 hp
  · exact clause1159 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp

private theorem clause1846 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v5 hp
  · exact clause1742 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1847 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 5 8 = 1) (v1 : P.sgn 6 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v0 hp
  · exact clause1745 P h v0 hp v1

private theorem clause1848 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.sgn 5 8 = 1) (v3 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v2 hp
  · exact clause1749 P h v0 v1 v2 hp v3

private theorem clause1849 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 4 6 = 1) (v1 : P.sgn 5 8 = 1) (v2 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v1 hp
  · exact clause1750 P h v0 v1 hp v2

private theorem clause1850 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 5 8 = 1) (v4 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v3 hp
  · exact clause1751 P h v0 v1 v2 v3 hp v4

private theorem clause1851 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v5 hp
  · exact clause1752 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause1852 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v5 hp
  · exact clause1753 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause1853 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v4 hp
  · exact clause1754 P h v0 v1 v2 v3 v4 hp v5

private theorem clause1854 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.sgn 5 8 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v4 hp
  · exact clause1760 P h v0 v1 v2 v3 v4 hp v5

private theorem clause1855 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 4 6 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v12 hp
  · exact clause1770 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp

private theorem clause1856 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v10 hp
  · exact clause1774 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp

private theorem clause1858 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1728 P h v0 v1 v2 hp
  · exact clause1796 P h v2 hp

private theorem clause1859 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 4 6 = -1) (v1 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1731 P h v0 v1 hp
  · exact clause1796 P h v1 hp

private theorem clause1860 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 4 6 = 1) (v4 : P.sgn 5 8 = -1) (v5 : P.sgn 6 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1732 P h v0 v1 v2 v3 v4 hp v5
  · exact clause1796 P h v4 hp

private theorem clause1861 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1733 P h v0 v1 v2 v3 hp
  · exact clause1796 P h v3 hp

private theorem clause1862 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 6 = 1) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 5 8 = -1) (v3 : P.sgn 6 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1734 P h v0 v1 v2 hp v3
  · exact clause1796 P h v2 hp

private theorem clause1863 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 4 6 = 1) (v1 : P.sgn 5 8 = -1) (v2 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1739 P h v0 v1 hp v2
  · exact clause1796 P h v1 hp

private theorem clause1865 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 8 2 6 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1797 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause1796 P h v5 hp

private theorem clause1867 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 5 8 = 1) (v10 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v9 hp
  · exact clause1807 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10

private theorem clause1871 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v5 hp
  · exact clause1821 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1872 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v5 hp
  · exact clause1822 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1874 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v4 hp
  · exact clause1824 P h v0 v1 v2 v3 v4 hp

private theorem clause1875 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 5 8 = 1) (v8 : P.sgn 6 8 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v7 hp
  · exact clause1826 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8

private theorem clause1886 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 2 3 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 2 8 = 1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 4 6 = -1) (v20 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v20 hp
  · exact clause1838 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 hp

private theorem clause1887 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v14 hp
  · exact clause1839 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp

private theorem clause1888 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v15 hp
  · exact clause1840 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp

private theorem clause1890 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v17 hp
  · exact clause1842 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 hp

private theorem clause1891 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v4 hp
  · exact clause1843 P h v0 v1 v2 v3 v4 hp

private theorem clause1892 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause1792 P h v13 hp
  · exact clause1844 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp

private theorem clause1893 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v5 hp
  · exact clause599 P h v0 v1 v2 v3 v4 hp

private theorem clause1894 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v8 hp
  · exact clause600 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause1895 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1356 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause602 P h v2 v8 v9 hp

private theorem clause1897 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 2 4 = true) (v7 : P.lt 6 2 8 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1358 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause602 P h v3 v12 v13 hp

private theorem clause1898 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1359 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause602 P h v3 v11 v12 hp

private theorem clause1899 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v3 hp
  · exact clause602 P h v0 v1 v2 hp

private theorem clause1903 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 6 2 8 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v7 hp
  · exact clause607 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause1906 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v6 hp
  · exact clause610 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1911 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v6 hp
  · exact clause1310 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1915 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v10 hp
  · exact clause1312 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause1917 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v11 hp
  · exact clause1317 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp

private theorem clause1921 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 2 4 = false) (v7 : P.lt 6 2 8 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v15 hp
  · exact clause1319 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp

private theorem clause1923 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v9 hp
  · exact clause1331 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp

private theorem clause1927 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v13 hp
  · exact clause1333 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp

private theorem clause1929 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v7 hp
  · exact clause1340 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause1931 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v11 hp
  · exact clause1342 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp

private theorem clause1938 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v10 hp
  · exact clause1352 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause1940 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v9 hp
  · exact clause1353 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp

private theorem clause1942 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v8 hp
  · exact clause1355 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause1943 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) (v10 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v10 hp
  · exact clause1360 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause1945 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v14 hp
  · exact clause1362 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp

private theorem clause1946 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v13 hp
  · exact clause1366 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp

private theorem clause1948 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v17 hp
  · exact clause1368 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 hp

private theorem clause1949 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v11 hp
  · exact clause1372 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp

private theorem clause1951 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v15 hp
  · exact clause1374 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp

private theorem clause1961 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v2 hp
  · exact clause1848 P h v0 v1 v2 hp

private theorem clause1962 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 4 6 = 1) (v1 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v1 hp
  · exact clause1849 P h v0 v1 hp

private theorem clause1963 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v3 hp
  · exact clause1850 P h v0 v1 v2 v3 hp

private theorem clause1964 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v5 hp
  · exact clause1851 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1965 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v5 hp
  · exact clause1852 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1966 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v4 hp
  · exact clause1853 P h v0 v1 v2 v3 v4 hp

private theorem clause1967 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v4 hp
  · exact clause1854 P h v0 v1 v2 v3 v4 hp

private theorem clause1968 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 4 6 = 1) (v4 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1860 P h v0 v1 v2 v3 v4 hp
  · exact clause1863 P h v3 v4 hp

private theorem clause1969 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 6 = 1) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1862 P h v0 v1 v2 hp
  · exact clause1863 P h v1 v2 hp

private theorem clause1971 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v9 hp
  · exact clause1867 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp

private theorem clause1975 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause1847 P h v7 hp
  · exact clause1875 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause1980 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v4
  · exact clause164 P h v0 v1 v2 v3 hp

private theorem clause1985 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v5
  · exact clause165 P h v0 v1 v2 v3 v4 hp

private theorem clause1989 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v5
  · exact clause166 P h v0 v1 v2 v3 v4 hp

private theorem clause1992 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v6
  · exact clause167 P h v0 v1 v3 v4 v5 hp v2

private theorem clause1997 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v7
  · exact clause627 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause2001 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v3
  · exact clause628 P h v0 v1 v2 hp

private theorem clause2004 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v6
  · exact clause1309 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause2008 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v9
  · exact clause1324 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp

private theorem clause2011 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v9
  · exact clause1326 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp

private theorem clause2033 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v8
  · exact clause1346 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause2048 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v12
  · exact clause1365 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp

private theorem clause2054 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v14
  · exact clause1370 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp

private theorem clause2057 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v15
  · exact clause1371 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp

private theorem clause2063 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v12
  · exact clause1376 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp

private theorem clause2066 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v13
  · exact clause1377 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp

private theorem clause2080 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v13
  · exact clause1817 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13

private theorem clause2081 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v12
  · exact clause1818 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12

private theorem clause2082 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v4
  · exact clause1846 P h v0 v1 v2 v3 hp v4

private theorem clause2083 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v11
  · exact clause1855 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11

private theorem clause2084 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) (v1 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1858 P h v0 hp v1
  · exact clause1859 P h hp v1

private theorem clause2085 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 2 8 = true) (v2 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1861 P h v0 v1 hp v2
  · exact clause1859 P h hp v2

private theorem clause2086 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1968 P h v0 v1 v2 hp v3
  · exact clause1859 P h hp v3

private theorem clause2087 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 6 = 1) (v1 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1969 P h v0 hp v1
  · exact clause1859 P h hp v1

private theorem clause2089 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v4
  · exact clause1871 P h v0 v1 v2 v3 hp v4

private theorem clause2090 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v4
  · exact clause1872 P h v0 v1 v2 v3 hp v4

private theorem clause2095 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 6 = true) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 5 2 3 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 2 8 = 1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v19
  · exact clause1886 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 hp v19

private theorem clause2096 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v13
  · exact clause1887 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13

private theorem clause2097 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v14
  · exact clause1888 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14

private theorem clause2098 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 7 = 1) (v16 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v16
  · exact clause1890 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp v16

private theorem clause2099 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v12
  · exact clause1892 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12

private theorem clause2100 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v4
  · exact clause1893 P h v0 v1 v2 v3 hp v4

private theorem clause2101 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v7
  · exact clause1894 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause2102 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v6
  · exact clause1929 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause2104 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v10
  · exact clause1931 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10

private theorem clause2105 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v8
  · exact clause1940 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8

private theorem clause2107 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v7
  · exact clause1942 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause2108 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v9
  · exact clause1943 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9

private theorem clause2110 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v13
  · exact clause1945 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13

private theorem clause2111 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v12
  · exact clause1946 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12

private theorem clause2113 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v16
  · exact clause1948 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp v16

private theorem clause2114 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v10
  · exact clause1949 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10

private theorem clause2116 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v14
  · exact clause1951 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14

private theorem clause2121 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause1962 P h hp v3
  · exact clause1967 P h v0 v1 v2 hp v3

private theorem clause2124 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1895 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause2086 P h hp v4 v7 v9

private theorem clause2129 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1897 P h v0 v1 v2 hp v3 v4 v5 v6 v8 v9 v10 v11 v12 v13
  · exact clause2086 P h hp v7 v12 v14

private theorem clause2131 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1898 P h v0 v1 v2 hp v3 v4 v5 v7 v8 v9 v10 v11 v12
  · exact clause2086 P h hp v6 v11 v13

private theorem clause2132 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 3 5 = -1) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1899 P h hp v1 v2 v3
  · exact clause1874 P h hp v0 v1 v2 v3

private theorem clause2134 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1899 P h hp v4 v5 v6
  · exact clause1903 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause2135 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1899 P h hp v3 v4 v5
  · exact clause1906 P h v0 v1 hp v2 v3 v4 v5

private theorem clause2136 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1899 P h hp v6 v7 v8
  · exact clause1971 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause2144 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1915 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2121 P h hp v3 v8 v9

private theorem clause2146 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1921 P h v0 v1 v2 hp v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause2121 P h hp v7 v14 v15

private theorem clause2150 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1927 P h v0 v1 hp v2 v3 v4 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause2121 P h hp v5 v12 v13

private theorem clause2151 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause1963 P h hp v0 v2 v4
  · exact clause1891 P h hp v1 v2 v3 v4

private theorem clause2155 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause2090 P h hp v0 v1 v2 v4
  · exact clause1891 P h hp v1 v2 v3 v4

private theorem clause2156 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 2 3 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 2 8 = 1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 3 7 = 1) (v19 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause2095 P h v0 v1 v2 hp v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
  · exact clause2089 P h hp v7 v16 v17 v19

private theorem clause2157 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 3 7 = -1) (v4 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause2100 P h hp v0 v2 v3 v4
  · exact clause2089 P h hp v0 v1 v2 v4

private theorem clause2158 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause2101 P h v0 v1 hp v2 v3 v4 v6 v7
  · exact clause2089 P h hp v2 v5 v6 v7

private theorem clause2162 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause2104 P h v0 v1 hp v2 v3 v5 v6 v7 v8 v9 v10
  · exact clause2121 P h hp v4 v9 v10

private theorem clause2164 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 2 8 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause2110 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause2121 P h hp v5 v11 v12

private theorem clause2166 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause2113 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause2121 P h hp v6 v14 v15

private theorem clause2168 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause2116 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause2121 P h hp v6 v12 v13

private theorem clause2173 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1095 P h v1 v2 v3 hp
  · exact clause1079 P h v0 v2 v3 hp

private theorem clause2174 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1126 P h v1 v2 v3 v4 hp
  · exact clause1079 P h v0 v3 v4 hp

private theorem clause2175 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1856 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9
  · exact clause1079 P h v1 v5 v8 hp

private theorem clause2176 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2096 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12
  · exact clause1079 P h v1 v6 v10 hp

private theorem clause2182 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 8 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2134 P h v0 v1 v2 v3 v5 hp v6
  · exact clause1079 P h v1 v3 v4 hp

private theorem clause2183 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2135 P h v0 v1 v2 v4 hp v5
  · exact clause1079 P h v1 v2 v3 hp

private theorem clause2184 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2136 P h v0 v1 v3 v4 v5 v6 v8 hp v9
  · exact clause1079 P h v2 v5 v7 hp

private theorem clause2187 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 2 3 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 2 8 = 1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 5 = -1) (v17 : P.sgn 3 6 = 1) (v18 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2156 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 hp v18
  · exact clause1079 P h v2 v11 v15 hp

private theorem clause2188 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1123 P h v1 v2 v3 v4 hp
  · exact clause1085 P h v0 v3 v4 hp

private theorem clause2192 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1110 P h v0 v1 v2 v3 hp
  · exact clause1116 P h v0 v1 v2 v3 hp

private theorem clause2193 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1082 P h v0 v2 hp
  · exact clause2082 P h v1 v3 v4 hp v5

private theorem clause2194 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1095 P h v1 v2 v3 hp
  · exact clause2082 P h v0 v4 v5 hp v6

private theorem clause2195 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1123 P h v1 v2 v3 v4 hp
  · exact clause2082 P h v0 v5 v6 hp v7

private theorem clause2196 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1126 P h v1 v2 v3 v4 hp
  · exact clause2082 P h v0 v5 v6 hp v7

private theorem clause2197 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1294 P h v1 v2 v3 v4 hp
  · exact clause2082 P h v0 v5 v6 hp v7

private theorem clause2205 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1082 P h v0 v1 hp
  · exact clause2084 P h hp v2

private theorem clause2206 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 8 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1095 P h v0 v1 v2 hp
  · exact clause2084 P h hp v3

private theorem clause2207 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1123 P h v0 v1 v2 v3 hp
  · exact clause2084 P h hp v4

private theorem clause2208 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1126 P h v0 v1 v2 v3 hp
  · exact clause2084 P h hp v4

private theorem clause2209 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1294 P h v0 v1 v2 v3 hp
  · exact clause2084 P h hp v4

private theorem clause2210 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 2 8 = false) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2124 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8
  · exact clause2084 P h hp v8

private theorem clause2212 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 2 8 = false) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 8 2 6 = true) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2129 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13
  · exact clause2084 P h hp v13

private theorem clause2213 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 8 = false) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 5 8 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2131 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12
  · exact clause2084 P h hp v12

private theorem clause2215 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2098 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp v15
  · exact clause2099 P h v0 v1 v2 v3 v4 v5 v10 v11 v12 v13 v14 hp v15

private theorem clause2222 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2132 P h v1 v2 hp v3
  · exact clause2151 P h v0 v1 v2 hp v3

private theorem clause2230 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2132 P h v1 v2 hp v3
  · exact clause2155 P h v0 v1 v2 hp v3

private theorem clause2231 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 7 8 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1082 P h v0 v2 hp
  · exact clause2157 P h v1 v3 v4 hp v5

private theorem clause2232 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1095 P h v1 v2 v3 hp
  · exact clause2157 P h v0 v4 v5 hp v6

private theorem clause2233 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1123 P h v1 v2 v3 v4 hp
  · exact clause2157 P h v0 v5 v6 hp v7

private theorem clause2234 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1126 P h v1 v2 v3 v4 hp
  · exact clause2157 P h v0 v5 v6 hp v7

private theorem clause2235 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1294 P h v1 v2 v3 v4 hp
  · exact clause2157 P h v0 v5 v6 hp v7

private theorem clause2236 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2083 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v12
  · exact clause2157 P h v3 v10 v11 hp v12

private theorem clause2240 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause2097 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v14
  · exact clause2157 P h v4 v12 v13 hp v14

private theorem clause2241 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause160 P h hp v1 v0
  · exact clause158 P h hp v1

private theorem clause2244 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1424 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause158 P h hp v4

private theorem clause2247 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1430 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause158 P h hp v4

private theorem clause2249 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1435 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause158 P h hp v4

private theorem clause2250 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1439 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause158 P h hp v4

private theorem clause2251 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1495 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause158 P h hp v4

private theorem clause2252 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1506 P h v0 v1 hp v2 v3 v4
  · exact clause158 P h hp v2

private theorem clause2253 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 5 2 3 = true) (v7 : P.lt 6 3 4 = true) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.sgn 2 8 = 1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 3 6 = 1) (v17 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause2187 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause158 P h hp v11

private theorem clause2254 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause665 P h v0 hp v1
  · exact clause159 P h hp v1 v0

private theorem clause2255 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v3
  · exact clause1493 P h v1 v2 hp v4 v5

private theorem clause2256 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v2
  · exact clause1497 P h v1 hp v3 v4

private theorem clause2257 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v3
  · exact clause1502 P h v0 v1 v2 hp v3 v4

private theorem clause2258 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v2
  · exact clause1503 P h v0 v1 hp v2 v3 v4

private theorem clause2260 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v2
  · exact clause1505 P h v0 v1 hp v2 v3 v4

private theorem clause2262 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v5
  · exact clause1509 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8

private theorem clause2265 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v5
  · exact clause1513 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8

private theorem clause2268 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v5
  · exact clause1517 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8

private theorem clause2270 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v0 hp v3
  · exact clause1519 P h v0 v1 v2 hp v3 v4 v5

private theorem clause2273 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.sgn 2 8 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v2 hp v10
  · exact clause2215 P h v0 v1 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13 v14 v15

private theorem clause2274 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v1 hp v8
  · exact clause2236 P h v0 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12

private theorem clause2277 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause657 P h v1 hp v8
  · exact clause2240 P h v0 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause2278 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1415 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2279 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1416 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2280 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1417 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2281 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1419 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2282 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1421 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2283 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1423 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2284 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1428 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2285 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1433 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2286 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1438 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2254 P h hp v3

private theorem clause2289 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2241 P h hp v3
  · exact clause2244 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause2292 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2241 P h hp v3
  · exact clause2247 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause2294 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2241 P h hp v3
  · exact clause2249 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause2295 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2241 P h hp v3
  · exact clause2250 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause2296 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2241 P h hp v3
  · exact clause2251 P h v0 hp v1 v2 v3 v4 v5

private theorem clause2297 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2241 P h hp v1
  · exact clause2252 P h hp v0 v1 v2 v3

private theorem clause2298 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.sgn 2 8 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2241 P h hp v10
  · exact clause2253 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause2299 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2255 P h hp v0 v1 v2 v3 v4
  · exact clause2254 P h hp v2

private theorem clause2300 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2256 P h hp v0 v1 v2 v3
  · exact clause2254 P h hp v1

private theorem clause2301 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2257 P h hp v0 v1 v2 v3
  · exact clause2254 P h hp v2

private theorem clause2302 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2258 P h hp v0 v1 v2 v3
  · exact clause2254 P h hp v1

private theorem clause2304 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2260 P h hp v0 v1 v2 v3
  · exact clause2254 P h hp v1

private theorem clause2306 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2262 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause2254 P h hp v4

private theorem clause2309 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2265 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause2254 P h hp v4

private theorem clause2312 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2268 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause2254 P h hp v4

private theorem clause2314 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2270 P h hp v0 v1 v2 v3 v4
  · exact clause2254 P h hp v2

private theorem clause2317 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2273 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause2254 P h hp v9

private theorem clause2318 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2274 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2254 P h hp v7

private theorem clause2321 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause2277 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause2254 P h hp v7

private theorem clause2334 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause1494 P h hp v1 v3 v4
  · exact clause2296 P h v0 hp v1 v2 v3 v4

private theorem clause2335 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause1494 P h hp v0 v2 v3
  · exact clause2299 P h hp v0 v1 v2 v3

private theorem clause2338 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2292 P h hp v1 v2 v3 v4 v5 v6
  · exact clause1496 P h hp v0 v4 v7

private theorem clause2340 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2294 P h hp v1 v2 v3 v4 v5 v6
  · exact clause1496 P h hp v0 v4 v7

private theorem clause2341 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2294 P h hp v1 v2 v3 v4 v5 v6
  · exact clause1501 P h hp v0 v4 v7

private theorem clause2344 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2297 P h hp v2 v3 v6
  · exact clause2289 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2347 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2297 P h hp v2 v3 v6
  · exact clause2295 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2348 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2298 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause1501 P h hp v4 v10 v13

private theorem clause2352 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2301 P h hp v0 v1 v3
  · exact clause2300 P h hp v1 v2 v3

private theorem clause2353 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2302 P h hp v2 v3 v6
  · exact clause2281 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2354 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2302 P h hp v2 v3 v6
  · exact clause2282 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2355 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2302 P h hp v2 v3 v6
  · exact clause2283 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2356 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2302 P h hp v2 v3 v6
  · exact clause2284 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2357 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2302 P h hp v2 v3 v6
  · exact clause2285 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2358 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2302 P h hp v2 v3 v6
  · exact clause2286 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2365 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2304 P h hp v2 v3 v6
  · exact clause2281 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2366 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2304 P h hp v2 v3 v6
  · exact clause2282 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2367 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2304 P h hp v2 v3 v6
  · exact clause2283 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2368 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2304 P h hp v2 v3 v6
  · exact clause2284 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2369 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2304 P h hp v2 v3 v6
  · exact clause2285 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2370 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2304 P h hp v2 v3 v6
  · exact clause2286 P h hp v0 v1 v2 v3 v4 v5

private theorem clause2372 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2306 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2278 P h hp v1 v2 v3 v4 v5 v6

private theorem clause2376 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2309 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2279 P h hp v1 v2 v3 v4 v5 v6

private theorem clause2380 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2312 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2280 P h hp v1 v2 v3 v4 v5 v6

private theorem clause2383 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause2314 P h hp v0 v1 v2 v3
  · exact clause1496 P h hp v0 v2 v3

private theorem clause2385 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1315 P h v1 v2 hp v3 v4 v5 v6 v7
  · exact clause1965 P h v0 v1 hp v3 v5 v8

private theorem clause2388 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1336 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10
  · exact clause1961 P h v4 hp v11

private theorem clause2393 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1399 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause1961 P h v2 hp v8

private theorem clause2394 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1399 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause2085 P h v2 hp v8

private theorem clause2396 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1401 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11
  · exact clause1800 P h v0 v3 v4 v5 hp v6 v7 v8 v9 v10 v12 v13

private theorem clause2397 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1401 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11
  · exact clause2182 P h v1 v2 hp v7 v11 v12 v13

private theorem clause2398 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1402 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10
  · exact clause1801 P h v0 v3 v4 hp v5 v6 v7 v8 v9 v11 v12

private theorem clause2402 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1402 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10
  · exact clause2182 P h v1 v2 hp v6 v10 v11 v12

private theorem clause2405 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1816 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause1961 P h v3 hp v10

private theorem clause2409 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1938 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10
  · exact clause1961 P h v4 hp v10

private theorem clause2410 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1964 P h v0 v1 hp v2 v4 v7
  · exact clause369 P h v0 v1 hp v3 v4 v5 v6

private theorem clause2411 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1964 P h v0 v1 hp v3 v5 v8
  · exact clause1313 P h v1 v2 hp v3 v4 v5 v6 v7

private theorem clause2412 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1964 P h v1 v2 hp v5 v7 v12
  · exact clause1334 P h v0 v2 v3 v4 hp v6 v7 v8 v9 v10 v11

private theorem clause2413 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1964 P h v0 v1 hp v3 v4 v5
  · exact clause1961 P h v2 hp v5

private theorem clause2415 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1975 P h v0 v1 hp v3 v4 v5 v6 v7
  · exact clause1961 P h v2 hp v7

private theorem clause2416 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause1975 P h v0 v1 hp v3 v4 v5 v6 v7
  · exact clause1965 P h v1 v2 hp v3 v5 v7

private theorem clause2420 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2048 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause1961 P h v3 hp v11

private theorem clause2421 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2057 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause1961 P h v4 hp v14

private theorem clause2422 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2066 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause1961 P h v4 hp v12

private theorem clause2425 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2080 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause1961 P h v4 hp v12

private theorem clause2426 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2081 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause1961 P h v3 hp v11

private theorem clause2427 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2105 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause1961 P h v3 hp v7

private theorem clause2428 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2107 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause1961 P h v2 hp v6

private theorem clause2429 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2144 P h v0 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause1313 P h v1 v2 hp v3 v4 v5 v6 v7

private theorem clause2432 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 6 3 4 = false) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2146 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause1961 P h v5 hp v14

private theorem clause2434 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2150 P h v0 v1 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause1334 P h v0 v2 v3 v4 hp v6 v7 v8 v9 v10 v11

private theorem clause2437 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2162 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause1961 P h v3 hp v10

private theorem clause2440 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2164 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause1961 P h v3 hp v11

private theorem clause2442 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2166 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause1961 P h v4 hp v14

private theorem clause2444 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2168 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause1961 P h v4 hp v12

private theorem clause2446 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2184 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause2182 P h v1 v2 hp v4 v6 v7 v8

private theorem clause2455 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2210 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause2085 P h v2 hp v7

private theorem clause2456 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = -1) (v14 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2212 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v9 v10 v11 v13 v14
  · exact clause1800 P h v0 v3 v4 v5 hp v7 v8 v9 v10 v11 v12 v14

private theorem clause2457 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause2213 P h v0 v1 v2 v3 v4 hp v5 v6 v8 v9 v10 v12 v13
  · exact clause1801 P h v0 v3 v4 hp v6 v7 v8 v9 v10 v11 v13

private theorem clause2458 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause743 P h hp v1 v5 v6
  · exact clause1992 P h v0 hp v2 v3 v4 v6 v7

private theorem clause2463 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 2 7 8 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause743 P h hp v1 v6 v7
  · exact clause2420 P h v0 hp v2 v3 v4 v5 v6 v8 v9 v10 v11 v12

private theorem clause2467 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1917 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9 v11 v12
  · exact clause2108 P h v0 hp v1 v4 v5 v6 v9 v10 v11 v12

private theorem clause2469 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1980 P h v0 hp v2 v3 v4
  · exact clause1985 P h v0 hp v1 v2 v3 v4

private theorem clause2470 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1980 P h v0 hp v4 v5 v9
  · exact clause2033 P h hp v1 v2 v3 v5 v6 v7 v8 v9

private theorem clause2471 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1980 P h v0 hp v5 v7 v12
  · exact clause2176 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause2474 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 2 8 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1980 P h v0 hp v5 v9 v14
  · exact clause2317 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause2475 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1980 P h v0 hp v3 v7 v11
  · exact clause2318 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2476 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1980 P h v0 hp v4 v7 v13
  · exact clause2321 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2478 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1997 P h v0 hp v1 v3 v5 v6 v7 v8
  · exact clause1989 P h v0 hp v2 v3 v4 v8

private theorem clause2479 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause1997 P h v0 hp v1 v4 v7 v8 v9 v10
  · exact clause2008 P h v0 hp v1 v2 v3 v5 v6 v7 v9 v10

private theorem clause2482 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2004 P h hp v1 v2 v3 v5 v6 v7
  · exact clause1989 P h v0 hp v2 v3 v4 v7

private theorem clause2483 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2011 P h v0 hp v2 v3 v4 v9 v10 v11 v14 v15
  · exact clause2348 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause2485 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2063 P h v0 hp v1 v2 v3 v4 v5 v6 v9 v10 v11 v12 v13
  · exact clause2054 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2486 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2102 P h hp v1 v2 v5 v6 v8 v9
  · exact clause2108 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9

private theorem clause2488 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2114 P h v0 hp v1 v2 v3 v4 v5 v8 v9 v10 v11
  · exact clause2111 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2489 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2175 P h hp v1 v2 v3 v5 v6 v7 v8 v9 v10
  · exact clause1992 P h v0 hp v2 v3 v4 v7 v10

private theorem clause2493 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 7 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2422 P h v0 hp v1 v2 v3 v4 v5 v6 v9 v10 v11 v12 v13
  · exact clause2421 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2496 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2425 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2426 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2498 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2427 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause2428 P h hp v0 v2 v3 v4 v5 v6

private theorem clause2500 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2432 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v13 v14
  · exact clause2440 P h v0 hp v1 v4 v5 v6 v7 v10 v11 v12 v13 v14

private theorem clause2502 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2437 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v10 v11
  · exact clause2440 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2504 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause2444 P h v0 hp v1 v2 v3 v4 v5 v6 v9 v10 v11 v12 v13
  · exact clause2442 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2505 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause1314 P h hp v0 v1 v4 v5 v6 v7
  · exact clause2188 P h hp v2 v3 v5 v7

private theorem clause2507 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause1335 P h v0 hp v1 v2 v5 v6 v7 v8 v9 v10
  · exact clause2188 P h hp v3 v4 v6 v10

private theorem clause2512 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause1966 P h v0 hp v1 v4 v6
  · exact clause2188 P h hp v2 v3 v4 v5

private theorem clause2514 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause1966 P h v0 hp v2 v4 v8
  · exact clause2429 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause2515 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause1966 P h v1 hp v4 v6 v12
  · exact clause2434 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause2516 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2158 P h v0 hp v1 v2 v3 v5 v6 v7
  · exact clause2231 P h hp v1 v4 v5 v6 v7

private theorem clause2517 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2173 P h hp v2 v4 v6
  · exact clause2410 P h v0 hp v1 v3 v4 v5 v6 v7

private theorem clause2518 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2173 P h hp v3 v5 v7
  · exact clause2411 P h v0 hp v1 v2 v4 v5 v6 v7 v8

private theorem clause2519 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2173 P h hp v5 v7 v11
  · exact clause2412 P h v0 v1 hp v2 v3 v4 v6 v7 v8 v9 v10 v11 v12

private theorem clause2520 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2173 P h hp v3 v4 v5
  · exact clause2413 P h v0 hp v1 v2 v4 v6

private theorem clause2521 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2174 P h hp v2 v3 v5 v7
  · exact clause2410 P h v0 hp v1 v4 v5 v6 v7 v8

private theorem clause2522 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2174 P h hp v3 v4 v6 v8
  · exact clause2411 P h v0 hp v1 v2 v5 v6 v7 v8 v9

private theorem clause2523 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2174 P h hp v5 v6 v8 v12
  · exact clause2412 P h v0 v1 hp v2 v3 v4 v7 v8 v9 v10 v11 v12 v13

private theorem clause2524 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2174 P h hp v3 v4 v5 v6
  · exact clause2413 P h v0 hp v1 v2 v5 v7

private theorem clause2525 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2183 P h v0 hp v2 v3 v5 v6
  · exact clause2193 P h hp v1 v3 v4 v5 v6

private theorem clause2526 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2385 P h v0 hp v1 v2 v5 v6 v7 v8 v9
  · exact clause2188 P h hp v3 v4 v6 v8

private theorem clause2528 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2388 P h v0 hp v1 v2 v3 v6 v7 v8 v9 v10 v11 v12
  · exact clause2188 P h hp v4 v5 v7 v11

private theorem clause2535 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2393 P h v0 hp v1 v2 v3 v4 v5 v6 v9
  · exact clause2193 P h hp v2 v6 v7 v8 v9

private theorem clause2536 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2393 P h v0 hp v1 v2 v3 v4 v5 v6 v9
  · exact clause2231 P h hp v2 v6 v7 v8 v9

private theorem clause2537 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2394 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause2205 P h hp v6 v7

private theorem clause2538 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2396 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause2205 P h hp v10 v12

private theorem clause2539 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = -1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2397 P h v0 v1 hp v2 v3 v4 v6 v7 v8 v9 v10 v11 v13 v14
  · exact clause2193 P h hp v5 v11 v12 v13 v14

private theorem clause2540 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2398 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2205 P h hp v9 v11

private theorem clause2543 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2402 P h v0 v1 hp v2 v3 v5 v6 v7 v8 v9 v10 v12 v13
  · exact clause2193 P h hp v4 v10 v11 v12 v13

private theorem clause2546 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2416 P h v0 v1 hp v2 v5 v6 v7 v9
  · exact clause2188 P h hp v3 v4 v6 v8

private theorem clause2549 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = -1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2446 P h v0 v1 hp v3 v4 v5 v6 v8 v9
  · exact clause2193 P h hp v2 v6 v7 v8 v9

private theorem clause2550 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2455 P h v0 hp v1 v2 v3 v4 v6 v7
  · exact clause2205 P h hp v5 v7

private theorem clause2551 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = -1) (v14 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2456 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14
  · exact clause2205 P h hp v11 v14

private theorem clause2552 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2457 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 v13
  · exact clause2205 P h hp v10 v13

private theorem clause2556 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2463 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2413 P h v1 hp v2 v3 v5 v11

private theorem clause2559 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2471 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12
  · exact clause2231 P h hp v4 v9 v10 v11 v12

private theorem clause2560 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2474 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14
  · exact clause2231 P h hp v4 v11 v12 v13 v14

private theorem clause2561 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2483 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause2231 P h hp v4 v11 v12 v13 v14

private theorem clause2566 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2485 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause2413 P h v1 hp v3 v4 v6 v13

private theorem clause2568 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2489 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v11
  · exact clause2231 P h hp v3 v8 v9 v10 v11

private theorem clause2573 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 7 8
  · exact clause2493 P h v0 hp v1 v2 v3 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause2188 P h hp v4 v5 v7 v11

private theorem clause2576 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2415 P h v0 hp v3 v4 v5 v6 v7 v11
  · exact clause2409 P h v0 hp v1 v2 v3 v5 v7 v8 v9 v10 v11

private theorem clause2577 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2415 P h v0 hp v3 v4 v5 v6 v7 v12
  · exact clause2467 P h v0 hp v1 v2 v3 v4 v5 v7 v8 v9 v10 v11 v12

private theorem clause2578 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) (v10 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2415 P h v0 hp v2 v3 v4 v5 v6 v10
  · exact clause2486 P h v0 hp v1 v2 v3 v4 v7 v8 v9 v10

private theorem clause2579 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2415 P h v0 hp v2 v3 v4 v5 v6 v9
  · exact clause2498 P h hp v1 v2 v4 v7 v8 v9

private theorem clause2587 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2458 P h v0 hp v1 v2 v3 v5 v6 v11
  · exact clause2516 P h hp v3 v4 v7 v8 v9 v10 v11

private theorem clause2594 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2517 P h hp v1 v2 v3 v4 v5 v6 v8
  · exact clause1911 P h hp v0 v1 v3 v5 v7 v8

private theorem clause2595 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2517 P h hp v3 v4 v5 v6 v9 v10 v12
  · exact clause1923 P h v0 hp v1 v2 v5 v7 v8 v9 v11 v12

private theorem clause2597 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2517 P h hp v3 v4 v5 v6 v9 v10 v13
  · exact clause2488 P h v0 hp v1 v2 v3 v5 v7 v8 v9 v11 v12 v13

private theorem clause2598 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2518 P h hp v0 v1 v2 v3 v4 v5 v6 v8
  · exact clause2514 P h hp v0 v1 v3 v4 v5 v6 v7 v8

private theorem clause2599 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2519 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12
  · exact clause2515 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause2601 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2520 P h hp v3 v4 v5 v7 v11 v14
  · exact clause2500 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause2602 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2520 P h hp v2 v3 v4 v6 v8 v11
  · exact clause2502 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v10 v11

private theorem clause2603 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2520 P h hp v2 v3 v4 v6 v10 v13
  · exact clause2504 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2604 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2521 P h hp v1 v2 v3 v4 v5 v6 v7 v9
  · exact clause1911 P h hp v0 v1 v4 v6 v8 v9

private theorem clause2605 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2521 P h hp v3 v4 v5 v6 v7 v10 v11 v13
  · exact clause1923 P h v0 hp v1 v2 v6 v8 v9 v10 v12 v13

private theorem clause2607 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2521 P h hp v3 v4 v5 v6 v7 v10 v11 v14
  · exact clause2488 P h v0 hp v1 v2 v3 v6 v8 v9 v10 v12 v13 v14

private theorem clause2608 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2522 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v9
  · exact clause2514 P h hp v0 v1 v4 v5 v6 v7 v8 v9

private theorem clause2609 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = 1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2523 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v13
  · exact clause2515 P h v0 hp v1 v2 v3 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2611 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 6 = 1) (v15 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2524 P h hp v3 v4 v5 v6 v8 v12 v15
  · exact clause2500 P h v0 hp v1 v2 v3 v4 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause2612 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2524 P h hp v2 v3 v4 v5 v7 v9 v12
  · exact clause2502 P h v0 hp v1 v2 v3 v6 v7 v8 v9 v10 v11 v12

private theorem clause2613 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) (v14 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2524 P h hp v2 v3 v4 v5 v7 v11 v14
  · exact clause2504 P h v0 hp v1 v2 v3 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause2614 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2526 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause2512 P h hp v1 v2 v3 v5 v7 v8

private theorem clause2618 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2535 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause2525 P h hp v1 v3 v5 v6 v7 v8

private theorem clause2619 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2536 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause2516 P h hp v1 v2 v4 v5 v6 v7 v8

private theorem clause2620 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2537 P h hp v0 v1 v2 v3 v4 v5 v7
  · exact clause2550 P h hp v0 v1 v2 v4 v5 v6 v7

private theorem clause2621 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2538 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v13
  · exact clause2551 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause2622 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = -1) (v13 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2539 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause2525 P h hp v4 v6 v10 v11 v12 v13

private theorem clause2623 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 5 8 = -1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2540 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9 v10 v12
  · exact clause2552 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause2624 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2543 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause2525 P h hp v3 v5 v9 v10 v11 v12

private theorem clause2627 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2546 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause2512 P h hp v1 v2 v3 v5 v7 v8

private theorem clause2630 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2549 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause2525 P h hp v1 v3 v5 v6 v7 v8

private theorem clause2632 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2556 P h v0 hp v1 v2 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause2512 P h hp v2 v3 v4 v6 v9 v12

private theorem clause2635 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 5 8 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause2566 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause2488 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v10 v11 v12

private theorem clause2636 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause1845 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause190 P h v9 hp

private theorem clause2637 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2222 P h v0 v1 v2 hp
  · exact clause190 P h v1 hp

private theorem clause2638 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2230 P h v0 v1 v2 hp
  · exact clause190 P h v1 hp

private theorem clause2639 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2232 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause190 P h v4 hp

private theorem clause2640 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2233 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause190 P h v5 hp

private theorem clause2641 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2234 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause190 P h v5 hp

private theorem clause2642 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2235 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause190 P h v5 hp

private theorem clause2644 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2469 P h v0 v1 v2 v3 hp
  · exact clause190 P h v4 hp

private theorem clause2646 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2475 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause190 P h v9 hp

private theorem clause2647 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2476 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause190 P h v11 hp

private theorem clause2651 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2559 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause190 P h v10 hp

private theorem clause2652 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2560 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause190 P h v12 hp

private theorem clause2653 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2561 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause190 P h v12 hp

private theorem clause2654 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2568 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause190 P h v9 hp

private theorem clause2657 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2587 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause190 P h v9 hp

private theorem clause2661 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2619 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause190 P h v6 hp

private theorem clause2671 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2577 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause1865 P h v0 v5 v6 v7 v10 hp

private theorem clause2672 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2578 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause1865 P h v0 v4 v5 v6 v8 hp

private theorem clause2679 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2630 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause1865 P h v0 v2 v3 v4 v6 hp

private theorem clause2689 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2001 P h v0 v1 v2 hp
  · exact clause2087 P h v2 hp

private theorem clause2690 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2405 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause2087 P h v10 hp

private theorem clause2692 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2470 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause2087 P h v8 hp

private theorem clause2693 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2478 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause2087 P h v7 hp

private theorem clause2694 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2479 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause2087 P h v9 hp

private theorem clause2695 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2482 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause2087 P h v6 hp

private theorem clause2696 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2496 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause2087 P h v10 hp

private theorem clause2701 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2573 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause2087 P h v13 hp

private theorem clause2702 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2576 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause2087 P h v10 hp

private theorem clause2703 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2579 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause2087 P h v8 hp

private theorem clause2710 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2594 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause2087 P h v7 hp

private theorem clause2711 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2595 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2087 P h v11 hp

private theorem clause2713 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2597 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause2087 P h v12 hp

private theorem clause2714 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2598 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause2087 P h v7 hp

private theorem clause2715 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2599 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2087 P h v11 hp

private theorem clause2717 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2601 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause2087 P h v13 hp

private theorem clause2718 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2602 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause2087 P h v10 hp

private theorem clause2719 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2603 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause2087 P h v12 hp

private theorem clause2720 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2604 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause2087 P h v8 hp

private theorem clause2721 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2605 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause2087 P h v12 hp

private theorem clause2723 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2607 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause2087 P h v13 hp

private theorem clause2724 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2608 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause2087 P h v8 hp

private theorem clause2725 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2609 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause2087 P h v12 hp

private theorem clause2727 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2611 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp
  · exact clause2087 P h v14 hp

private theorem clause2728 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2612 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2087 P h v11 hp

private theorem clause2729 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2613 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause2087 P h v13 hp

private theorem clause2739 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2632 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2087 P h v11 hp

private theorem clause2742 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2635 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2087 P h v11 hp

private theorem clause2743 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2194 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause2206 P h v1 v2 v3 hp

private theorem clause2747 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2195 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause2207 P h v1 v2 v3 v4 hp

private theorem clause2751 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2528 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2207 P h v4 v5 v7 v11 hp

private theorem clause2753 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2614 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause2207 P h v2 v3 v5 v7 hp

private theorem clause2756 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2627 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause2207 P h v2 v3 v5 v7 hp

private theorem clause2757 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2196 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause2208 P h v1 v2 v3 v4 hp

private theorem clause2761 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2197 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause2209 P h v1 v2 v3 v4 hp

private theorem clause2773 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2618 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause2620 P h v0 v1 v2 v3 v4 v5 v7 hp

private theorem clause2774 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2622 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause2621 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp

private theorem clause2775 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 8 (by decide) with hp | hp
  · exact clause2624 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2623 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp

private theorem clause2776 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2671 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause148 P h v4 v10 hp

private theorem clause2777 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2672 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause148 P h v3 v8 hp

private theorem clause2778 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2690 P h v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 hp
  · exact clause148 P h v4 v10 hp

private theorem clause2779 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2693 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause148 P h v3 v6 hp

private theorem clause2780 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2694 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp
  · exact clause148 P h v4 v8 hp

private theorem clause2781 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2695 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause148 P h v3 v6 hp

private theorem clause2782 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2696 P h v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 hp
  · exact clause148 P h v4 v10 hp

private theorem clause2785 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2701 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause148 P h v3 v12 hp

private theorem clause2786 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2702 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause148 P h v4 v10 hp

private theorem clause2787 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2703 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause148 P h v3 v8 hp

private theorem clause2792 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2710 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause148 P h v1 v7 hp

private theorem clause2793 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2711 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause148 P h v3 v11 hp

private theorem clause2795 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2713 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause148 P h v3 v11 hp

private theorem clause2796 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2714 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause148 P h v1 v7 hp

private theorem clause2797 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2715 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause148 P h v3 v11 hp

private theorem clause2799 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2717 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause148 P h v4 v12 hp

private theorem clause2800 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2718 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause148 P h v3 v9 hp

private theorem clause2801 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2719 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause148 P h v3 v11 hp

private theorem clause2802 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2720 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause148 P h v1 v8 hp

private theorem clause2803 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2721 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause148 P h v3 v12 hp

private theorem clause2805 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2723 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause148 P h v3 v12 hp

private theorem clause2806 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2724 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause148 P h v1 v8 hp

private theorem clause2807 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2725 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause148 P h v3 v12 hp

private theorem clause2809 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 8 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2727 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp
  · exact clause148 P h v4 v13 hp

private theorem clause2810 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2728 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause148 P h v3 v10 hp

private theorem clause2811 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2729 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause148 P h v3 v12 hp

private theorem clause2813 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2739 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause148 P h v2 v10 hp

private theorem clause2816 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2742 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause148 P h v3 v10 hp

private theorem clause2817 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause147 P h v0 v1 hp
  · exact clause2637 P h v0 v1 hp

private theorem clause2818 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2639 P h v0 v1 v2 v3 v4 hp
  · exact clause2638 P h v0 v4 hp

private theorem clause2819 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2640 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause2638 P h v0 v5 hp

private theorem clause2820 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2641 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause2638 P h v0 v5 hp

private theorem clause2821 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2642 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause2638 P h v0 v5 hp

private theorem clause2823 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2646 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause2638 P h v3 v9 hp

private theorem clause2824 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2647 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp
  · exact clause2638 P h v4 v11 hp

private theorem clause2825 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2651 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp
  · exact clause2638 P h v4 v10 hp

private theorem clause2826 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 8 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2652 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause2638 P h v4 v12 hp

private theorem clause2827 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 8 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2653 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause2638 P h v4 v12 hp

private theorem clause2828 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2654 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause2638 P h v3 v9 hp

private theorem clause2829 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2657 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause2638 P h v3 v9 hp

private theorem clause2830 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2661 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause2638 P h v1 v6 hp

private theorem clause2832 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2692 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause2638 P h v4 v8 hp

private theorem clause2833 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2689 P h v1 v6 hp
  · exact clause2679 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause2835 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 8 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2689 P h v0 v4 hp
  · exact clause2743 P h v0 v1 v2 v3 v4 hp

private theorem clause2836 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2689 P h v0 v5 hp
  · exact clause2747 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause2837 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2689 P h v0 v5 hp
  · exact clause2757 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause2838 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2689 P h v0 v5 hp
  · exact clause2761 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause2841 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 8 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2689 P h v1 v6 hp
  · exact clause2773 P h v0 v1 v2 v3 v4 v5 v6 hp

private theorem clause2842 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2689 P h v4 v11 hp
  · exact clause2774 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp

private theorem clause2843 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 8 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause2689 P h v3 v10 hp
  · exact clause2775 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp

private theorem clause2848 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2636 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause72 P h hp v5

private theorem clause2854 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2756 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause72 P h hp v5

private theorem clause2861 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2776 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9
  · exact clause72 P h hp v6

private theorem clause2862 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2777 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause72 P h hp v5

private theorem clause2863 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2778 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9
  · exact clause72 P h hp v6

private theorem clause2864 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2782 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9
  · exact clause72 P h hp v6

private theorem clause2867 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2786 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9
  · exact clause72 P h hp v6

private theorem clause2868 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2787 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause72 P h hp v5

private theorem clause2872 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2792 P h v0 v1 v2 v3 hp v5 v6 v7
  · exact clause72 P h hp v4

private theorem clause2873 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 2 6 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2796 P h v0 v1 v2 v3 hp v5 v6 v7
  · exact clause72 P h hp v4

private theorem clause2875 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2799 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause72 P h hp v7

private theorem clause2876 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2800 P h v0 v1 v2 v3 v4 v5 hp v7 v8 v9
  · exact clause72 P h hp v6

private theorem clause2880 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 8 2 6 = true) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2809 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12
  · exact clause72 P h hp v8

private theorem clause2883 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2813 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9
  · exact clause72 P h hp v6

private theorem clause2885 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2818 P h v0 v1 hp v3 v4
  · exact clause72 P h hp v2

private theorem clause2888 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2821 P h v0 v1 v2 hp v4 v5
  · exact clause72 P h hp v3

private theorem clause2889 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2827 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause72 P h hp v7

private theorem clause2890 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2828 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause72 P h hp v5

private theorem clause2891 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2829 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause72 P h hp v5

private theorem clause2892 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2830 P h v0 v1 v2 hp v4 v5 v6
  · exact clause72 P h hp v3

private theorem clause2894 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2833 P h v0 v1 v2 hp v3 v4 v5
  · exact clause72 P h hp v3

private theorem clause2896 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2835 P h v0 v1 hp v3 v4
  · exact clause72 P h hp v2

private theorem clause2899 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2838 P h v0 v1 v2 hp v4 v5
  · exact clause72 P h hp v3

private theorem clause2900 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 8 2 6 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2841 P h v0 v1 v2 hp v4 v5 v6
  · exact clause72 P h hp v3

private theorem clause2901 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2842 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause72 P h hp v6

private theorem clause2902 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2843 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9
  · exact clause72 P h hp v5

private theorem clause2903 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause1121 P h v0 v1 hp v2
  · exact clause1106 P h v0 v1 hp v2

private theorem clause2905 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2792 P h v0 v1 v3 v4 hp v5 v6 v7
  · exact clause1107 P h v2 v3 hp v6

private theorem clause2906 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2793 P h v0 v1 v2 v3 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause1107 P h v4 v5 hp v10

private theorem clause2908 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2795 P h v0 v1 v2 v3 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause1107 P h v4 v5 hp v10

private theorem clause2909 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2796 P h v0 v1 v3 v4 hp v5 v6 v7
  · exact clause1107 P h v2 v3 hp v6

private theorem clause2910 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2797 P h v0 v1 v2 v3 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause1107 P h v4 v5 hp v10

private theorem clause2913 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2801 P h v0 v1 v2 v3 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause1107 P h v4 v5 hp v10

private theorem clause2914 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2818 P h v0 v2 hp v3 v4
  · exact clause1107 P h v1 v2 hp v3

private theorem clause2915 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2835 P h v0 v2 hp v3 v4
  · exact clause1107 P h v1 v2 hp v3

private theorem clause2917 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2802 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause1108 P h v2 v3 hp v6

private theorem clause2918 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2803 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause1108 P h v4 v5 hp v10

private theorem clause2920 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2805 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause1108 P h v4 v5 hp v10

private theorem clause2921 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2806 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause1108 P h v2 v3 hp v6

private theorem clause2922 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2807 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause1108 P h v4 v5 hp v10

private theorem clause2924 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2810 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9
  · exact clause1108 P h v4 v5 hp v8

private theorem clause2925 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2811 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause1108 P h v4 v5 hp v10

private theorem clause2926 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2820 P h v0 v1 v2 hp v3 v4
  · exact clause1108 P h v1 v2 hp v3

private theorem clause2927 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2837 P h v0 v1 v2 hp v3 v4
  · exact clause1108 P h v1 v2 hp v3

private theorem clause2928 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause1122 P h v0 v1 hp v2
  · exact clause1109 P h v0 v1 hp v2

private theorem clause2929 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2505 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause2192 P h v2 v3 hp v6

private theorem clause2930 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 8 2 6 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2507 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9
  · exact clause2192 P h v3 v4 hp v9

private theorem clause2932 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2751 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10
  · exact clause2192 P h v4 v5 hp v10

private theorem clause2933 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2753 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause2192 P h v2 v3 hp v6

private theorem clause2936 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2785 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11
  · exact clause2192 P h v4 v5 hp v10

private theorem clause2938 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2816 P h v0 v1 v2 v3 v6 hp v7 v8 v9 v10 v11
  · exact clause2192 P h v4 v5 hp v10

private theorem clause2939 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2819 P h v0 v1 v2 hp v3 v4
  · exact clause2192 P h v1 v2 hp v3

private theorem clause2940 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2836 P h v0 v1 v2 hp v3 v4
  · exact clause2192 P h v1 v2 hp v3

private theorem clause2942 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2821 P h v3 v4 v5 hp v7 v8
  · exact clause2823 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8

private theorem clause2943 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2818 P h v4 v5 hp v9 v10
  · exact clause2824 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause2944 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 8 (by decide) with hp | hp
  · exact clause2825 P h v0 v1 v2 v3 v4 hp v7 v8 v9 v10 v11
  · exact clause2826 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11

private theorem clause2945 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause1307 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause1308 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause2946 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2779 P h v0 hp v1 v2 v3 v4 v5
  · exact clause2781 P h v0 hp v1 v2 v3 v4 v5

private theorem clause2947 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2780 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause136 P h hp v2 v4 v5 v0 v6

private theorem clause2948 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2832 P h v0 hp v1 v2 v3 v6 v7 v8 v10
  · exact clause2942 P h v0 hp v2 v3 v4 v5 v6 v9 v10

private theorem clause2949 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2832 P h v0 hp v1 v2 v3 v5 v6 v7 v9
  · exact clause2943 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause2950 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2832 P h v0 hp v1 v2 v3 v6 v7 v8 v10
  · exact clause2944 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause2951 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2848 P h v0 hp v1 v2 v4 v5 v6 v7 v8
  · exact clause1325 P h v0 hp v1 v2 v3 v5 v6 v7

private theorem clause2952 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2861 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause2862 P h v0 hp v2 v3 v4 v5 v7 v8

private theorem clause2955 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2864 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause2863 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause2956 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 8 2 6 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2868 P h v0 hp v2 v3 v4 v5 v7 v8
  · exact clause2867 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause2957 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 8 2 6 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2875 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause2876 P h v0 hp v2 v3 v4 v5 v6 v8 v9 v10

private theorem clause2958 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2880 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2924 P h v0 hp v2 v3 v4 v5 v6 v9 v10 v11

private theorem clause2959 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2890 P h v0 hp v2 v3 v6 v7 v9 v10 v11
  · exact clause2889 P h v0 hp v1 v2 v3 v4 v5 v7 v8 v9 v10 v11

private theorem clause2960 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2891 P h v0 hp v2 v3 v6 v7 v9 v10 v11
  · exact clause2889 P h v0 hp v1 v2 v3 v4 v5 v7 v8 v9 v10 v11

private theorem clause2961 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 8 2 6 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2901 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2902 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9

private theorem clause2962 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2908 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2906 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2964 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2913 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2910 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2965 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2920 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2918 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2967 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2925 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2922 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause2968 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = true) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2936 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2932 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9 v10

private theorem clause2969 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 8 2 6 = false) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause2938 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause2930 P h v0 hp v1 v4 v5 v6 v7 v8 v9 v10

private theorem clause2971 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2854 P h v0 v2 v3 v4 hp v5 v7
  · exact clause2883 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8

private theorem clause2976 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2872 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause2873 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause2978 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2894 P h v0 v2 hp v3 v5 v6
  · exact clause2900 P h v1 v2 hp v3 v4 v5 v6

private theorem clause2979 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2894 P h v0 v3 hp v4 v7 v8
  · exact clause2961 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause2980 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2905 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause2909 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause2981 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2917 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause2921 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause2982 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 6 2 4 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2929 P h v0 v1 v2 v3 hp v4 v5
  · exact clause2933 P h v0 v1 v2 v3 hp v4 v5

private theorem clause2983 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2951 P h v0 v1 v2 v3 hp v4 v5 v6 v8
  · exact clause2892 P h v2 v3 hp v4 v6 v7 v8

private theorem clause2984 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2952 P h v0 v1 v2 v3 hp v5 v6 v7 v9
  · exact clause2957 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9

private theorem clause2985 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2952 P h v0 v1 v2 v3 hp v6 v7 v8 v10
  · exact clause2958 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause2986 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2956 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause2955 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause2987 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2959 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause2960 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause2988 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2962 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause2964 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause2989 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2965 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause2967 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause2990 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 8 2 6
  · exact clause2969 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10
  · exact clause2968 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause2991 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2644 P h v0 hp v2 v5 v9
  · exact clause2948 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause2992 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2644 P h v0 hp v2 v4 v8
  · exact clause2949 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause2993 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2644 P h v0 hp v2 v5 v9
  · exact clause2950 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause2994 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2947 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause2946 P h v0 hp v2 v3 v5 v6

private theorem clause2995 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2971 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause2982 P h hp v1 v2 v3 v5 v6

private theorem clause2997 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2978 P h v0 hp v2 v3 v5 v6 v7
  · exact clause2979 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause2998 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2983 P h v0 v1 hp v2 v5 v6 v7 v8 v9
  · exact clause2987 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause2999 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2984 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause2976 P h hp v2 v3 v4 v6 v7 v8

private theorem clause3000 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2985 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2981 P h hp v2 v3 v4 v7 v8 v9

private theorem clause3001 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2986 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause2945 P h v0 v1 hp v2 v3 v4 v5

private theorem clause3002 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2988 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2980 P h hp v2 v3 v4 v7 v8 v9

private theorem clause3003 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2989 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2981 P h hp v2 v3 v4 v7 v8 v9

private theorem clause3004 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 6 3 4 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause2990 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause2982 P h hp v2 v3 v4 v7 v8

private theorem clause3005 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause111 P h v0 v4 v5 hp
  · exact clause2991 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause3006 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause111 P h v0 v3 v4 hp
  · exact clause2992 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause3007 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause111 P h v0 v4 v5 hp
  · exact clause2993 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause3008 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause199 P h hp v2 v3 v0
  · exact clause2334 P h hp v0 v1 v2 v3

private theorem clause3009 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause200 P h hp v2 v3 v0
  · exact clause112 P h v0 v1 v2 hp

private theorem clause3010 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause200 P h hp v3 v5 v0
  · exact clause2994 P h hp v0 v1 v2 v3 v4 v5

private theorem clause3011 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause200 P h hp v5 v8 v0
  · exact clause3002 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause3012 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause200 P h hp v5 v8 v0
  · exact clause3003 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause3013 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause200 P h hp v5 v8 v0
  · exact clause3004 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause3014 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause201 P h hp v2 v3 v0
  · exact clause113 P h v0 v1 v2 hp

private theorem clause3015 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause201 P h hp v5 v8 v0
  · exact clause2998 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause3016 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause2995 P h hp v1 v2 v3 v4 v6 v7 v8
  · exact clause202 P h hp v5 v8 v0

private theorem clause3017 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause2997 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause202 P h hp v3 v6 v0

private theorem clause3018 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause2999 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause202 P h hp v4 v7 v0

private theorem clause3019 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause3000 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause202 P h hp v5 v8 v0

private theorem clause3020 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause3001 P h hp v0 v1 v2 v3 v4 v5
  · exact clause202 P h hp v3 v5 v0

private theorem clause3021 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v3
  · exact clause2885 P h hp v0 v1 v2 v3

private theorem clause3022 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v4
  · exact clause2888 P h hp v0 v1 v2 v3 v4

private theorem clause3023 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v3
  · exact clause2914 P h hp v0 v1 v2 v3

private theorem clause3024 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v3
  · exact clause2926 P h hp v0 v1 v2 v3

private theorem clause3025 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v3
  · exact clause2939 P h hp v0 v1 v2 v3

private theorem clause3026 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v7
  · exact clause3005 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause3027 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v6
  · exact clause3006 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause3028 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v7
  · exact clause3007 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause3029 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause2817 P h hp v7
  · exact clause3015 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause3030 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3010 P h v0 hp v3 v4 v5 v7
  · exact clause2915 P h hp v1 v2 v6 v7

private theorem clause3031 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3010 P h v0 hp v3 v4 v5 v7
  · exact clause2927 P h hp v1 v2 v6 v7

private theorem clause3032 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3010 P h v0 hp v3 v4 v5 v7
  · exact clause2940 P h hp v1 v2 v6 v7

private theorem clause3033 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3011 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause2915 P h hp v1 v2 v6 v7

private theorem clause3034 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3012 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause2927 P h hp v1 v2 v6 v7

private theorem clause3035 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3013 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause2940 P h hp v1 v2 v6 v7

private theorem clause3036 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3016 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause2940 P h hp v1 v2 v6 v7

private theorem clause3037 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3018 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause2896 P h hp v1 v2 v5 v6

private theorem clause3038 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3019 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause2927 P h hp v1 v2 v6 v7

private theorem clause3040 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3020 P h v0 hp v3 v4 v5 v7
  · exact clause2899 P h hp v1 v2 v3 v6 v7

private theorem clause3042 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3020 P h v0 hp v3 v4 v5 v7
  · exact clause2940 P h hp v1 v2 v6 v7

private theorem clause3043 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause3020 P h v0 hp v1 v2 v3 v5
  · exact clause3017 P h v0 hp v1 v2 v3 v4 v5

private theorem clause3044 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v2 v3
  · exact clause2338 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3045 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v2 v3
  · exact clause2340 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3046 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v2 v3
  · exact clause2341 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3047 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v2 v3
  · exact clause3029 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3048 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v2 v3
  · exact clause3036 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3049 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v1 v2
  · exact clause3037 P h hp v0 v1 v2 v3 v4 v5

private theorem clause3050 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v2 v3
  · exact clause3038 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3051 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v2 v3
  · exact clause3040 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3052 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v2 v3
  · exact clause3042 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3053 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause110 P h hp v0 v1
  · exact clause3043 P h hp v0 v1 v2 v3 v4

private theorem clause3054 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2335 P h hp v2 v3 v6
  · exact clause3030 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3055 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2335 P h hp v2 v3 v6
  · exact clause3031 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3056 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2335 P h hp v2 v3 v6
  · exact clause3032 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3057 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2335 P h hp v2 v3 v6
  · exact clause3033 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3058 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2335 P h hp v2 v3 v6
  · exact clause3034 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3059 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2335 P h hp v2 v3 v6
  · exact clause3035 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause3060 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2352 P h hp v0 v1 v2
  · exact clause2383 P h hp v0 v1 v2

private theorem clause3061 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2372 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3014 P h hp v2 v3 v6

private theorem clause3062 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2376 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3014 P h hp v2 v3 v6

private theorem clause3063 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause2380 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3014 P h hp v2 v3 v6

private theorem clause3064 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause3008 P h hp v0 v1 v2
  · exact clause3009 P h hp v0 v1 v2

private theorem clause3065 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause3026 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause3014 P h hp v2 v3 v6

private theorem clause3066 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause3027 P h hp v0 v1 v2 v3 v4 v5
  · exact clause3014 P h hp v1 v2 v5

private theorem clause3067 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause3028 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause3014 P h hp v2 v3 v6

private theorem clause3068 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2344 P h v0 v1 v2 v3 hp v4 v5
  · exact clause2347 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3069 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2353 P h v0 v1 v2 v3 hp v4 v5
  · exact clause2356 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3070 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2354 P h v0 v1 v2 v3 hp v4 v5
  · exact clause2357 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3071 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2355 P h v0 v1 v2 v3 hp v4 v5
  · exact clause2358 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3072 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2365 P h v0 v1 v2 v3 hp v4 v5
  · exact clause2368 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3073 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2366 P h v0 v1 v2 v3 hp v4 v5
  · exact clause2369 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3074 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause2367 P h v0 v1 v2 v3 hp v4 v5
  · exact clause2370 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3075 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3051 P h v0 v1 v2 v3 hp v4 v5
  · exact clause3044 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3076 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3053 P h v2 v3 hp v4 v5
  · exact clause3045 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3077 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3047 P h v0 v1 v2 v3 hp v4 v5
  · exact clause3046 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3078 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3052 P h v0 v1 v2 v3 hp v4 v5
  · exact clause3048 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3079 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3053 P h v1 v2 hp v3 v4
  · exact clause3049 P h v0 v1 v2 hp v3 v4

private theorem clause3080 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3053 P h v2 v3 hp v4 v5
  · exact clause3050 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3081 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3054 P h v0 v1 v2 v3 hp v4 v5
  · exact clause3057 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3082 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3055 P h v0 v1 v2 v3 hp v4 v5
  · exact clause3058 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3083 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3056 P h v0 v1 v2 v3 hp v4 v5
  · exact clause3059 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3084 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3066 P h v1 v2 v3 hp v4 v5
  · exact clause3061 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3085 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3065 P h v0 v1 v2 v3 hp v4 v5
  · exact clause3062 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3086 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause3067 P h v0 v1 v2 v3 hp v4 v5
  · exact clause3063 P h v0 v1 v2 v3 hp v4 v5

private theorem clause3087 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3075 P h v0 v1 v2 hp v3 v4
  · exact clause3064 P h v2 hp v4

private theorem clause3088 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3076 P h v0 v1 v2 hp v3 v4
  · exact clause3064 P h v2 hp v4

private theorem clause3089 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3078 P h v0 v1 v2 hp v3 v4
  · exact clause3064 P h v2 hp v4

private theorem clause3090 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3079 P h v0 v1 hp v2 v3
  · exact clause3064 P h v1 hp v3

private theorem clause3091 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3080 P h v0 v1 v2 hp v3 v4
  · exact clause3064 P h v2 hp v4

private theorem clause3092 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3077 P h v0 v1 v2 hp v3 v4
  · exact clause3068 P h v0 v1 v2 hp v3 v4

private theorem clause3093 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3084 P h v0 v1 v2 hp v3 v4
  · exact clause3069 P h v0 v1 v2 hp v3 v4

private theorem clause3094 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3085 P h v0 v1 v2 hp v3 v4
  · exact clause3070 P h v0 v1 v2 hp v3 v4

private theorem clause3095 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3086 P h v0 v1 v2 hp v3 v4
  · exact clause3071 P h v0 v1 v2 hp v3 v4

private theorem clause3096 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3060 P h v2 hp v4
  · exact clause3072 P h v0 v1 v2 hp v3 v4

private theorem clause3097 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3060 P h v2 hp v4
  · exact clause3073 P h v0 v1 v2 hp v3 v4

private theorem clause3098 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3060 P h v2 hp v4
  · exact clause3074 P h v0 v1 v2 hp v3 v4

private theorem clause3099 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3060 P h v2 hp v4
  · exact clause3081 P h v0 v1 v2 hp v3 v4

private theorem clause3100 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3060 P h v2 hp v4
  · exact clause3082 P h v0 v1 v2 hp v3 v4

private theorem clause3101 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause3060 P h v2 hp v4
  · exact clause3083 P h v0 v1 v2 hp v3 v4

private theorem clause3102 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3093 P h v0 v1 hp v2 v3
  · exact clause3021 P h v1 hp v2 v3

private theorem clause3103 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3094 P h v0 v1 hp v2 v3
  · exact clause3022 P h v0 v1 hp v2 v3

private theorem clause3104 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3097 P h v0 v1 hp v2 v3
  · exact clause3087 P h v0 v1 hp v2 v3

private theorem clause3105 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3098 P h v0 v1 hp v2 v3
  · exact clause3088 P h v0 v1 hp v2 v3

private theorem clause3106 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3101 P h v0 v1 hp v2 v3
  · exact clause3089 P h v0 v1 hp v2 v3

private theorem clause3107 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3096 P h v0 v1 hp v2 v3
  · exact clause3090 P h v1 hp v2 v3

private theorem clause3108 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3099 P h v0 v1 hp v2 v3
  · exact clause3090 P h v1 hp v2 v3

private theorem clause3109 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3100 P h v0 v1 hp v2 v3
  · exact clause3091 P h v0 v1 hp v2 v3

private theorem clause3110 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause3095 P h v0 v1 hp v2 v3
  · exact clause3092 P h v0 v1 hp v2 v3

private theorem clause3111 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3108 P h v0 v1 v2 hp
  · exact clause3023 P h v0 v1 v2 hp

private theorem clause3112 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3109 P h v0 v1 v2 hp
  · exact clause3024 P h v0 v1 v2 hp

private theorem clause3113 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3106 P h v0 v1 v2 hp
  · exact clause3025 P h v0 v1 v2 hp

private theorem clause3114 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3107 P h v0 v1 v2 hp
  · exact clause3102 P h v0 v1 v2 hp

private theorem clause3115 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3104 P h v0 v1 v2 hp
  · exact clause3103 P h v0 v1 v2 hp

private theorem clause3116 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause3105 P h v0 v1 v2 hp
  · exact clause3110 P h v0 v1 v2 hp

private theorem clause3117 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause2903 P h hp v0 v1
  · exact clause3115 P h hp v0 v1

private theorem clause3118 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause3112 P h hp v0 v1
  · exact clause3116 P h hp v0 v1

private theorem clause3119 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause3113 P h hp v0 v1
  · exact clause2928 P h hp v0 v1

private theorem clause3120 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause3114 P h hp v0 v1
  · exact clause3111 P h hp v0 v1

private theorem clause3121 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause3117 P h hp v0
  · exact clause3119 P h hp v0

private theorem clause3122 (P : Pattern eightVertex4) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause3120 P h hp v0
  · exact clause3118 P h hp v0

private theorem clause3123 (P : Pattern eightVertex4) (h : Satisfies P)  : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause3121 P h hp
  · exact clause3122 P h hp

theorem eight_vertex_case_4 (P : Pattern eightVertex4) : ¬ Satisfies P := by
  intro h
  exact clause3123 P h
theorem eight_vertex_entry_4 : (instances 8)[4]? =
    some ("dumbbell_3_5_1_rot0", eightVertex4) := rfl

end Thrackle

#print axioms Thrackle.eight_vertex_case_4
#print axioms Thrackle.eight_vertex_entry_4
