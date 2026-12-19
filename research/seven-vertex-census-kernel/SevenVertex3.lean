import SevenVertexSupport
namespace Thrackle
def sevenVertex3 : Inst := ⟨7, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 4)], [(0, [0, 2, 3]), (4, [4, 7, 5])]⟩
open SevenVertexSupport

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 5 7 = true) (v2 : P.lt 0 4 7 = false) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 4 5 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 5 7 = false) (v2 : P.lt 0 4 7 = true) : False := by
  have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 7 5 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 4 7 = true) (v2 : P.lt 1 3 7 = false) : False := by
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 3 4 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 4 7 = false) (v2 : P.lt 1 3 7 = true) : False := by
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 7 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 4 5 = true) (v1 : P.lt 1 5 7 = true) (v2 : P.lt 1 4 7 = false) : False := by
  have rev0 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 1 4 5 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) : False := by
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 4 5 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = true) : False := by
  have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 7 5 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 4 7 = false) : False := by
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 4 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause8 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 1 7 = false) : False := by
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 1 5 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause9 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 3 5 7 = false) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 5 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause10 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 6 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause11 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause12 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause13 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause14 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 5 0 3 = false) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause15 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 5 0 3 = true) : False := by
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause16 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 5 1 3 = true) : False := by
  have rev0 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 3 2 1 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause17 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause18 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause19 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 3 = false) (v2 : P.lt 7 0 3 = true) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause20 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 7 0 3 = false) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 0 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause21 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 7 0 3 = true) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause22 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 7 1 3 = false) : False := by
  have rev0 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 1 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause23 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.lt 0 4 7 = true) : False := by
  have h88 := h.k1 0 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause24 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = 1) (v2 : P.lt 0 4 5 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.lt 0 4 7 = true) (v5 : P.lt 0 5 7 = false) : False := by
  have h88 := h.k1 0 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause25 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 5 = -1) (v2 : P.lt 0 4 5 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.lt 0 4 7 = false) (v5 : P.lt 0 5 7 = true) : False := by
  have h88 := h.k1 0 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause26 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 5 = -1) (v2 : P.lt 0 4 5 = true) (v3 : P.sgn 0 7 = -1) : False := by
  have h88 := h.k1 0 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause27 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 5 = -1) (v2 : P.lt 0 4 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.lt 0 4 7 = true) (v5 : P.lt 0 5 7 = true) : False := by
  have h88 := h.k1 0 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause28 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.lt 0 5 7 = false) : False := by
  have h88 := h.k1 0 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.not_lt 0 5 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause29 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  have h89 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h89
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause30 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  have h90 := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := h90
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause31 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause32 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause33 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause34 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause35 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) : False := by
  have h95 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause36 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) : False := by
  have h95 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause37 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause38 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause39 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 7 = -1) : False := by
  have h96 := k2Parity P 0 3 4 3 4 4 7 <|
    h.k2 0 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause40 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 7 = 1) : False := by
  have h96 := k2Parity P 0 3 4 3 4 4 7 <|
    h.k2 0 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause41 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 0 7 = 1) (v2 : P.lt 0 5 7 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.lt 0 5 6 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause42 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 1 3 = -1) : False := by
  have h107 := h.k1 1 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 3 (by decide)
  have equation := h107
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0] at equation

private theorem clause43 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 1 7 = -1) (v3 : P.lt 1 4 7 = true) : False := by
  have h108 := h.k1 1 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 4 (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause44 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 1 7 = 1) (v3 : P.lt 1 5 7 = true) : False := by
  have h108 := h.k1 1 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 4 (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause45 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.sgn 1 5 = 1) (v2 : P.lt 1 4 5 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 1 4 7 = true) : False := by
  have h108 := h.k1 1 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 4 (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause46 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.sgn 1 5 = 1) (v2 : P.lt 1 4 5 = false) (v3 : P.sgn 1 7 = 1) : False := by
  have h108 := h.k1 1 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 4 (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause47 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.sgn 1 5 = 1) (v2 : P.lt 1 4 5 = true) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 1 4 7 = true) (v5 : P.lt 1 5 7 = false) : False := by
  have h108 := h.k1 1 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 4 (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.not_lt 1 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 1 5 7 (by decide) (by decide) (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause48 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause49 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause50 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause51 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 1 4 = -1) (v5 : P.lt 1 3 4 = true) (v6 : P.sgn 1 5 = 1) (v7 : P.lt 1 3 5 = false) : False := by
  have h116 := k2Parity P 1 0 4 0 3 4 5 <|
    h.k2 1 (by decide) 0 4 0 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 5 (by decide)
  have rev7 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have equation := h116
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause52 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 5 1 3 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.lt 1 3 4 = false) (v7 : P.sgn 1 5 = 1) (v8 : P.lt 1 3 5 = false) : False := by
  have h122 := k2Parity P 1 0 4 2 3 4 5 <|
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
  have equation := h122
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause53 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.lt 1 3 4 = false) (v7 : P.sgn 1 7 = -1) (v8 : P.lt 1 3 7 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause54 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.lt 1 3 4 = true) (v7 : P.sgn 1 7 = -1) (v8 : P.lt 1 3 7 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause55 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 1 4 = -1) (v5 : P.lt 1 3 4 = true) (v6 : P.sgn 1 7 = -1) (v7 : P.lt 1 3 7 = false) : False := by
  have h123 := k2Parity P 1 0 4 2 3 4 7 <|
    h.k2 1 (by decide) 0 4 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 1 4 (by decide)
  have rev5 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 7 (by decide)
  have rev7 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have equation := h123
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause56 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 5 1 3 = false) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 1 3 4 = false) (v5 : P.sgn 1 5 = 1) : False := by
  have h127 := k2Parity P 1 3 4 3 4 4 5 <|
    h.k2 1 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.sgn_anti 1 4 (by decide)
  have rev4 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 5 (by decide)
  have equation := h127
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause57 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 1 3 4 = false) (v5 : P.sgn 1 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause58 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 1 3 4 = true) (v5 : P.sgn 1 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause59 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 1 3 4 = true) (v5 : P.sgn 1 7 = 1) (v6 : P.lt 1 3 7 = true) (v7 : P.lt 1 4 7 = true) : False := by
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
  have rev6 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have equation := h128
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause60 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 5 1 3 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 7 1 3 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.lt 1 3 4 = true) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 1 7 = -1) : False := by
  have h129 := k2Parity P 1 3 4 3 4 5 7 <|
    h.k2 1 (by decide) 3 4 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 1 4 (by decide)
  have rev6 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 1 5 (by decide)
  have rev8 := P.sgn_anti 1 7 (by decide)
  have equation := h129
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, rev8, v8] at equation

private theorem clause61 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 4 7 = true) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause62 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 5 = 1) (v2 : P.lt 2 4 5 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 5 7 = false) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause63 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 5 = 1) (v2 : P.lt 2 4 5 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 2 4 7 = true) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause64 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 5 = 1) (v2 : P.lt 2 4 5 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 2 5 7 = false) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause65 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 5 = -1) (v2 : P.lt 2 4 5 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 5 7 = true) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause66 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 5 = -1) (v2 : P.lt 2 4 5 = true) (v3 : P.sgn 2 7 = -1) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause67 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 5 = -1) (v2 : P.lt 2 4 5 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 2 4 7 = true) (v5 : P.lt 2 5 7 = true) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause68 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 5 7 = false) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause69 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 4 7 = false) : False := by
  have h139 := h.k1 2 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 4 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause70 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  have h140 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h140
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause71 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause72 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause73 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause74 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause75 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause76 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause77 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause78 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause79 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause80 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause81 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause82 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause83 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause84 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause85 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause86 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) : False := by
  have h146 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have equation := h146
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause87 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 4 7 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause88 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 4 7 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause89 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) : False := by
  have h147 := k2Parity P 2 3 4 3 4 4 7 <|
    h.k2 2 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause90 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 4 7 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause91 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = 1) : False := by
  have h147 := k2Parity P 2 3 4 3 4 4 7 <|
    h.k2 2 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause92 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 2 4 5 = true) (v5 : P.sgn 2 7 = -1) : False := by
  have h148 := k2Parity P 2 3 4 3 4 5 7 <|
    h.k2 2 (by decide) 3 4 3 4 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause93 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.lt 2 4 7 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause94 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 2 6 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 2 6 = -1) (v4 : P.lt 2 4 6 = true) (v5 : P.lt 2 4 7 = false) : False := by
  have h154 := k2Parity P 2 4 6 4 7 6 7 <|
    h.k2 2 (by decide) 4 6 4 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h154
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause95 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.lt 2 4 6 = true) (v6 : P.lt 2 4 7 = false) : False := by
  have h154 := k2Parity P 2 4 6 4 7 6 7 <|
    h.k2 2 (by decide) 4 6 4 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h154
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause96 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 5 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 6 = -1) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 5 7 = false) : False := by
  have h156 := k2Parity P 2 4 6 5 7 6 7 <|
    h.k2 2 (by decide) 4 6 5 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 5 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h156
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

private theorem clause97 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 5 = -1) (v1 : P.sgn 2 6 = 1) (v2 : P.lt 2 5 6 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 2 5 7 = false) (v5 : P.lt 2 6 7 = true) : False := by
  have h157 := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 5 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h157
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause98 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 5 = 1) (v1 : P.sgn 2 6 = 1) (v2 : P.lt 2 5 6 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 2 5 7 = true) : False := by
  have h157 := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 5 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 5 7 (by decide) (by decide) (by decide)
  have equation := h157
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause99 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 3 5 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 3 5 7 = true) : False := by
  have h158 := h.k1 3 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 5 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause100 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 3 5 = 1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 3 5 7 = false) : False := by
  have h158 := h.k1 3 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 5 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause101 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 3 5 = 1) (v1 : P.sgn 3 7 = 1) : False := by
  have h158 := h.k1 3 (by decide) 4 4 7 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 3 5 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1] at equation

private theorem clause102 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 5 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  have h160 := k2Parity P 3 1 4 0 1 4 5 <|
    h.k2 3 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause103 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 1 3 4 = false) (v2 : P.lt 1 3 5 = false) (v3 : P.lt 5 1 3 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  have h160 := k2Parity P 3 1 4 0 1 4 5 <|
    h.k2 3 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause104 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.lt 1 3 4 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  have h161 := k2Parity P 3 1 4 0 1 4 7 <|
    h.k2 3 (by decide) 1 4 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have equation := h161
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause105 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 1 7 = false) : False := by
  have h161 := k2Parity P 3 1 4 0 1 4 7 <|
    h.k2 3 (by decide) 1 4 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := h161
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause106 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  have h161 := k2Parity P 3 1 4 0 1 4 7 <|
    h.k2 3 (by decide) 1 4 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h161
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause107 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.lt 1 3 5 = false) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 1 3 7 = true) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  have h162 := k2Parity P 3 1 4 0 1 5 7 <|
    h.k2 3 (by decide) 1 4 0 1 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 3 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.sgn_anti 3 7 (by decide)
  have equation := h162
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7] at equation

private theorem clause108 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.lt 1 3 5 = true) (v3 : P.lt 1 3 7 = false) (v4 : P.lt 7 1 3 = false) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  have h162 := k2Parity P 3 1 4 0 1 5 7 <|
    h.k2 3 (by decide) 1 4 0 1 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 3 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.sgn_anti 3 7 (by decide)
  have equation := h162
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7] at equation

private theorem clause109 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause110 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  have h166 := k2Parity P 3 2 4 1 2 4 7 <|
    h.k2 3 (by decide) 2 4 1 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have equation := h166
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause111 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 1 3 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause112 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 1 5 = false) (v7 : P.sgn 3 7 = -1) (v8 : P.lt 3 1 7 = false) : False := by
  have h167 := k2Parity P 3 2 4 1 2 5 7 <|
    h.k2 3 (by decide) 2 4 1 2 5 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 7 (by decide)
  have rev8 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := h167
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause113 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  have h170 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h170
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause114 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  have h170 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h170
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause115 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  have h173 := k2Parity P 3 4 6 4 7 6 7 <|
    h.k2 3 (by decide) 4 6 4 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h173
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause116 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = -1) : False := by
  have h177 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have equation := h177
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1] at equation

private theorem clause117 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 0 2 = true) : False := by
  have h177 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h177
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause118 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 4 0 2 = false) : False := by
  have h177 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h177
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause119 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 6 0 4 = true) (v2 : P.lt 0 4 7 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.lt 4 0 2 = true) (v8 : P.sgn 4 6 = -1) : False := by
  have h181 := k2Parity P 4 0 6 0 2 6 7 <|
    h.k2 4 (by decide) 0 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 4 (by decide)
  have rev6 := P.sgn_anti 2 4 (by decide)
  have rev7 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 4 6 (by decide)
  have equation := h181
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8] at equation

private theorem clause120 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 1 4 = -1) : False := by
  have h182 := k2Parity P 4 0 1 0 3 0 1 <|
    h.k2 4 (by decide) 0 1 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 1 4 (by decide)
  have equation := h182
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause121 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 6 = -1) : False := by
  have h185 := k2Parity P 4 0 6 0 3 6 7 <|
    h.k2 4 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have equation := h185
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause122 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 1 4 = -1) : False := by
  have h187 := k2Parity P 4 0 2 2 3 1 2 <|
    h.k2 4 (by decide) 0 2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 1 4 (by decide)
  have equation := h187
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause123 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 6 3 4 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 4 2 6 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause124 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 4 6 = -1) : False := by
  have h189 := k2Parity P 4 0 6 2 3 6 7 <|
    h.k2 4 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have equation := h189
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause125 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 4 6 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause126 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 4 6 = 1) : False := by
  have h195 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 4 6 (by decide)
  have equation := h195
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0] at equation

private theorem clause127 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 0 2 = true) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause128 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 2 5 (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause129 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 2 3 = false) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause130 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause131 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = 1) : False := by
  have h196 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause132 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 0 5 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.lt 5 0 2 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause133 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 0 5 7 = true) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 5 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause134 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.lt 5 0 3 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.lt 5 1 3 = true) : False := by
  have h201 := k2Parity P 5 0 1 0 3 0 1 <|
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
  have equation := h201
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause135 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 0 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause136 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 1 5 = 1) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = true) : False := by
  have h206 := k2Parity P 5 0 2 2 3 1 2 <|
    h.k2 5 (by decide) 0 2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 1 5 (by decide)
  have rev4 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have equation := h206
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause137 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause138 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause139 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 5 = true) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause140 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 5 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause141 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 5 2 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause142 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 3 5 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause143 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 1 5 = -1) (v2 : P.lt 5 0 1 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 5 0 2 = false) : False := by
  have h209 := k2Parity P 5 1 2 0 1 1 2 <|
    h.k2 5 (by decide) 1 2 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := h209
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause144 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 1 5 = -1) (v2 : P.lt 5 0 1 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 1 2 = false) : False := by
  have h209 := k2Parity P 5 1 2 0 1 1 2 <|
    h.k2 5 (by decide) 1 2 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 5 (by decide)
  have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have equation := h209
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause145 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 1 4 5 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.lt 5 0 3 = false) : False := by
  have h210 := k2Parity P 5 1 3 0 1 3 4 <|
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
  have equation := h210
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause146 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.sgn 3 5 = -1) : False := by
  have h214 := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have equation := h214
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause147 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.sgn 3 5 = -1) : False := by
  have h214 := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have equation := h214
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause148 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 2 6 = -1) (v3 : P.lt 6 2 3 = false) : False := by
  have h215 := h.k1 6 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have equation := h215
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause149 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 2 6 = 1) (v3 : P.lt 6 0 2 = true) : False := by
  have h215 := h.k1 6 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h215
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause150 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 5 6 = true) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 2 5 6 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.lt 6 0 2 = true) (v8 : P.sgn 4 6 = -1) (v9 : P.lt 6 0 4 = false) : False := by
  have h220 := k2Parity P 6 0 4 0 2 4 5 <|
    h.k2 6 (by decide) 0 4 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have rev7 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 4 6 (by decide)
  have rev9 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := h220
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9] at equation

private theorem clause151 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 4 6 = -1) (v8 : P.lt 6 2 4 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause152 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 6 3 4 = true) : False := by
  have h233 := k2Parity P 6 0 4 2 3 4 7 <|
    h.k2 6 (by decide) 0 4 2 3 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h233
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause153 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 6 3 4 = true) : False := by
  have h244 := k2Parity P 6 3 4 3 4 4 5 <|
    h.k2 6 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h244
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause154 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 6 3 4 = false) : False := by
  have h245 := k2Parity P 6 3 4 3 4 4 7 <|
    h.k2 6 (by decide) 3 4 3 4 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h245
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause155 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 4 6 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause156 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 4 6 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause157 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = -1) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause158 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause159 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause160 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause161 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 7 0 2 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause162 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 7 0 2 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause163 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause164 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 1 7 = -1) (v4 : P.lt 7 0 1 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause165 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 3 7 = -1) (v6 : P.lt 7 0 3 = false) : False := by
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
  have rev6 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := h250
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause166 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.lt 7 0 2 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause167 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 6 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.lt 7 0 2 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause168 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 6 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause169 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 0 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause170 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 0 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause171 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 0 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause172 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 1 3 = true) : False := by
  have h257 := k2Parity P 7 0 2 2 3 1 2 <|
    h.k2 7 (by decide) 0 2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 7 (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have equation := h257
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause173 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 7 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.lt 7 1 2 = false) (v7 : P.lt 7 1 3 = false) : False := by
  have h257 := k2Parity P 7 0 2 2 3 1 2 <|
    h.k2 7 (by decide) 0 2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 7 (by decide)
  have rev6 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have equation := h257
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause174 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause175 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause176 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause177 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause178 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.lt 7 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause179 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause180 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 7 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause181 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 7 2 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause182 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause183 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 1 4 7 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.lt 7 0 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause184 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 7 = false) (v3 : P.lt 1 6 7 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.lt 7 0 1 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause185 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 7 = true) (v3 : P.lt 1 6 7 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.lt 7 0 1 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause186 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 7 = false) (v3 : P.lt 1 6 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = 1) (v6 : P.lt 7 0 1 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause187 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 7 = true) (v3 : P.lt 1 6 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause188 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 1 4 7 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 7 2 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause189 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 4 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.lt 7 1 2 = true) (v6 : P.sgn 3 7 = 1) : False := by
  have h263 := k2Parity P 7 2 3 1 2 3 4 <|
    h.k2 7 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := h263
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause190 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 5 7 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = -1) : False := by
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
  have equation := h264
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause191 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 5 7 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 1 7 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.lt 7 1 2 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause192 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 5 7 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.lt 7 1 2 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause193 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 5 7 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = -1) : False := by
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
  have equation := h264
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause194 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 0 4 7 = false) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 4 6 = false) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause150 P h v1 v0 v4 v7 v3 v10 v12 v8 v13 hp
  · exact clause119 P h v1 hp v2 v4 v5 v9 v11 v6 v13

private theorem clause195 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 4 0 2 = true) (v6 : P.lt 4 2 6 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 3 4 = false) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause194 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v9 v10 v11 v12 v13
  · exact clause121 P h hp v1 v8 v9 v13

private theorem clause196 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause148 P h v4 v8 v7 hp
  · exact clause93 P h hp v3 v1 v2 v5 v7 v6 v0

private theorem clause197 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause148 P h v5 v7 v6 hp
  · exact clause151 P h v1 v3 v0 v2 v6 v7 hp v8 v4

private theorem clause198 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause132 P h hp v0 v1 v2 v4 v7 v3
  · exact clause41 P h v4 v5 v0 v6 hp

private theorem clause200 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause133 P h hp v0 v1 v2 v3 v6
  · exact clause41 P h v3 v4 v0 v5 hp

private theorem clause201 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 5 7 = true) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 4 2 6 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 3 4 = false) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = -1) (v16 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause133 P h hp v0 v2 v4 v11 v14
  · exact clause195 P h hp v1 v2 v3 v5 v6 v7 v8 v9 v10 v12 v13 v15 v16

private theorem clause202 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause95 P h v2 hp v4 v5 v6 v0 v1
  · exact clause125 P h v0 hp v1 v3 v4 v7

private theorem clause203 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause197 P h v0 v1 v3 v4 hp v6 v9 v10 v11
  · exact clause196 P h v2 v4 hp v5 v6 v7 v8 v9 v10

private theorem clause204 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 4 7 = true) (v1 : P.lt 1 5 7 = false) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 1 4 5
  · exact clause45 P h v2 v3 hp v4 v0
  · exact clause47 P h v2 v3 hp v4 v0 v1

private theorem clause206 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 4 7 = false) (v1 : P.lt 1 5 7 = true) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 1 4 5
  · exact clause46 P h v2 v3 hp v4
  · exact clause4 P h hp v1 v0

private theorem clause207 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 5 = false) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 7 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 4 5
  · exact clause46 P h v5 v6 hp v7
  · exact clause145 P h v0 v1 v2 hp v4 v6 v8 v3

private theorem clause208 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause94 P h hp v3 v4 v5 v0 v1
  · exact clause202 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause210 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 4 6 = false) (v5 : P.lt 2 5 7 = true) (v6 : P.lt 2 4 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 3 4 = false) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 6 = 1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 6 = -1) (v16 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause201 P h v0 v1 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause123 P h v2 v4 v9 v13 v16 hp

private theorem clause211 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 6 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 3 5 6 = true) (v5 : P.lt 6 3 4 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause203 P h v1 v2 v3 v4 hp v6 v7 v8 v9 v10 v11 v12
  · exact clause123 P h v0 v2 v5 v8 v12 hp

private theorem clause212 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause30 P h v0 hp v1 v3 v4 v5
  · exact clause13 P h hp v2 v3

private theorem clause213 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 1 = false) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 1 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause30 P h v3 hp v4 v5 v6 v7
  · exact clause51 P h v3 hp v2 v8 v9 v0 v10 v1

private theorem clause214 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause30 P h v0 hp v1 v2 v3 v4
  · exact clause143 P h v4 v5 hp v6 v2

private theorem clause216 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause34 P h hp v2 v1 v3 v4 v5
  · exact clause144 P h v4 v6 hp v7 v1 v0

private theorem clause217 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause198 P h v0 v1 v2 v3 v5 v6 hp v7
  · exact clause149 P h hp v9 v8 v4

private theorem clause220 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 4 5 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 5 7 = true) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 6 = 1) (v16 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause200 P h v0 v2 v4 v9 v10 hp v12
  · exact clause211 P h v1 v2 v3 v5 v6 v7 v8 hp v11 v13 v14 v15 v16

private theorem clause222 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 4 6 = false) (v5 : P.lt 2 5 7 = true) (v6 : P.lt 2 4 7 = false) (v7 : P.lt 3 5 6 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 6 0 2 = true) (v10 : P.lt 6 3 4 = false) (v11 : P.lt 7 2 3 = false) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 6 = 1) (v19 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause210 P h v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v12 v13 hp v14 v15 v17 v19
  · exact clause211 P h v2 v3 v4 v6 v7 v10 v11 hp v14 v16 v17 v18 v19

private theorem clause223 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 1 5 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause52 P h v3 v4 v2 hp v6 v7 v0 v8 v1
  · exact clause16 P h v4 v5 hp

private theorem clause224 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 5 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause56 P h v1 hp v4 v5 v0 v6
  · exact clause16 P h v2 v3 hp

private theorem clause227 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 3 1 7 = true) (v4 : P.lt 5 0 3 = true) (v5 : P.lt 7 1 3 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause60 P h v2 hp v3 v5 v7 v8 v0 v9 v10
  · exact clause134 P h v2 v1 v6 v11 v4 v9 hp

private theorem clause228 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause103 P h v3 v0 v1 hp v5 v6
  · exact clause16 P h v2 v4 hp

private theorem clause229 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause107 P h v3 v5 v0 hp v1 v6 v7 v8
  · exact clause16 P h v2 v4 hp

private theorem clause230 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause124 P h v0 v1 v2 v3 hp

private theorem clause231 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause152 P h v0 v1 v2 v4 v5 hp v3

private theorem clause232 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause153 P h v0 v2 hp v1

private theorem clause233 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 3 4 = false) (v2 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause154 P h v0 v2 hp v1

private theorem clause234 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause155 P h v0 v1 v2 hp

private theorem clause235 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause156 P h v0 v1 v2 hp

private theorem clause236 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause208 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause238 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 4 5 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 4 6 = false) (v4 : P.lt 2 5 7 = true) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause220 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp

private theorem clause240 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 4 6 = false) (v5 : P.lt 2 5 7 = true) (v6 : P.lt 2 4 7 = false) (v7 : P.lt 3 5 6 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 6 0 2 = true) (v10 : P.lt 6 3 4 = false) (v11 : P.lt 7 2 3 = false) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause126 P h hp
  · exact clause222 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 hp

private theorem clause241 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause184 P h v0 hp v1 v2 v7 v8 v5
  · exact clause166 P h v0 hp v3 v4 v7 v9 v6

private theorem clause242 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 1 5 7 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause185 P h v0 hp v1 v2 v7 v8 v5
  · exact clause166 P h v0 hp v3 v4 v7 v9 v6

private theorem clause244 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = 1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause186 P h v0 hp v1 v2 v6 v7 v5
  · exact clause168 P h v0 hp v3 v4 v6 v8

private theorem clause245 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 5 7 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 2 5 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause187 P h v0 hp v1 v2 v6 v7
  · exact clause167 P h v0 hp v3 v4 v6 v8 v5

private theorem clause247 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause230 P h hp v0 v2 v3
  · exact clause7 P h hp v1 v0

private theorem clause248 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause230 P h hp v0 v3 v4
  · exact clause231 P h hp v1 v2 v3 v5 v6

private theorem clause249 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause230 P h hp v0 v1 v2
  · exact clause236 P h hp v0 v1 v2 v3 v4

private theorem clause251 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 4 5 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 6 7 = true) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause238 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause7 P h hp v5 v4

private theorem clause253 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 6 = false) (v4 : P.lt 2 5 7 = true) (v5 : P.lt 2 4 7 = false) (v6 : P.lt 2 6 7 = true) (v7 : P.lt 3 5 6 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 6 0 2 = true) (v10 : P.lt 6 3 4 = false) (v11 : P.lt 7 2 3 = false) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause240 P h v0 v1 v2 v3 hp v4 v5 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
  · exact clause7 P h hp v6 v5

private theorem clause254 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause79 P h v1 v2 v0 hp v5 v7
  · exact clause84 P h v2 v4 hp v3 v7 v6

private theorem clause255 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause81 P h v1 v2 v0 hp v5 v7
  · exact clause85 P h v2 v4 hp v3 v7 v6

private theorem clause257 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause82 P h v2 v4 hp v3 v7 v6
  · exact clause80 P h v1 v2 v0 hp v5 v7

private theorem clause258 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause83 P h v2 v4 hp v3 v7 v6
  · exact clause78 P h v1 v2 v0 hp v5 v7

private theorem clause260 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause12 P h hp v0 v1
  · exact clause29 P h hp v1 v2

private theorem clause261 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause31 P h hp v2 v1 v3 v4 v5
  · exact clause11 P h hp v0 v1

private theorem clause262 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause32 P h hp v2 v1 v3 v4 v5
  · exact clause11 P h hp v0 v1

private theorem clause263 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause33 P h hp v1 v0 v2 v3 v4
  · exact clause29 P h hp v0 v3

private theorem clause264 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause48 P h hp v0 v2 v3
  · exact clause11 P h hp v0 v1

private theorem clause265 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 1 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause48 P h hp v0 v3 v4
  · exact clause29 P h hp v1 v2

private theorem clause266 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause49 P h hp v2 v0 v3 v4 v5
  · exact clause11 P h hp v0 v1

private theorem clause267 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause49 P h hp v2 v0 v3 v5 v6
  · exact clause29 P h hp v1 v4

private theorem clause268 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause50 P h hp v2 v0 v3 v4 v5
  · exact clause11 P h hp v0 v1

private theorem clause269 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause50 P h hp v2 v0 v3 v5 v6
  · exact clause29 P h hp v1 v4

private theorem clause270 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause212 P h hp v1 v2 v3 v4 v5
  · exact clause11 P h hp v0 v1

private theorem clause271 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 1 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause213 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause11 P h hp v3 v4

private theorem clause272 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause214 P h hp v1 v2 v3 v4 v5 v6
  · exact clause11 P h hp v0 v1

private theorem clause275 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 1 3 4 = false) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause3 P h v1 hp v2
  · exact clause183 P h v0 v2 v3 hp v5 v6 v7 v4

private theorem clause278 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause188 P h v1 v3 hp v2 v5 v6 v7 v4
  · exact clause2 P h v0 hp v1

private theorem clause281 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause189 P h v0 hp v1 v5 v6 v2 v7
  · exact clause43 P h v3 v4 v5 hp

private theorem clause282 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause189 P h v0 hp v2 v6 v7 v3 v8
  · exact clause204 P h hp v1 v4 v5 v6

private theorem clause283 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 1 5 7 = true) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause206 P h hp v2 v3 v4 v5
  · exact clause2 P h v0 hp v1

private theorem clause284 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 1 5 7 = true) (v3 : P.lt 3 1 7 = true) (v4 : P.lt 7 1 3 = true) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 1 4 7
  · exact clause206 P h hp v2 v6 v7 v8
  · exact clause59 P h v3 v4 v5 v6 v0 v8 v1 hp

private theorem clause285 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause190 P h v1 hp v2 v3 v7 v8
  · exact clause241 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause286 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 1 5 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause242 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause193 P h v1 hp v2 v3 v7 v8

private theorem clause287 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 5 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = 1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause244 P h v0 v1 hp v2 v3 v4 v6 v7 v8
  · exact clause191 P h v1 hp v2 v3 v7 v8 v5

private theorem clause288 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 5 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause245 P h v0 v1 hp v2 v3 v5 v6 v7 v8
  · exact clause192 P h v1 hp v2 v3 v7 v8 v4

private theorem clause290 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause97 P h v5 v7 hp v6 v0 v1
  · exact clause140 P h hp v0 v2 v3 v5 v8 v4

private theorem clause291 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause97 P h v5 v7 hp v6 v0 v1
  · exact clause141 P h hp v0 v2 v3 v5 v8 v4

private theorem clause292 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause98 P h v3 v5 hp v4 v0
  · exact clause142 P h hp v0 v1 v2 v3 v6

private theorem clause293 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 6 0 2 = true) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause217 P h v0 hp v1 v4 v6 v7 v8 v9 v10 v12
  · exact clause140 P h hp v1 v2 v3 v9 v11 v5

private theorem clause296 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 4 5 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 6 3 4 = false) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 6 = -1) (v15 : P.sgn 3 5 = 1) (v16 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause251 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9 v10 v11 v12 v13 v14 v16
  · exact clause142 P h hp v2 v5 v6 v12 v15

private theorem clause297 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 6 7 = true) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 3 5 7 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 6 0 2 = true) (v10 : P.lt 6 3 4 = false) (v11 : P.lt 7 2 3 = false) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 2 6 = -1) (v18 : P.sgn 3 5 = 1) (v19 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 5 6
  · exact clause253 P h v0 v1 v2 hp v3 v4 v5 v6 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v19
  · exact clause142 P h hp v3 v6 v7 v15 v18

private theorem clause298 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause254 P h v4 v5 hp v7 v8 v11 v12 v13
  · exact clause293 P h v0 v1 v2 v3 v5 v6 hp v9 v10 v11 v13 v14 v15

private theorem clause300 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause257 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause255 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause301 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 6 7 = true) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 3 5 7 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 6 3 4 = false) (v12 : P.lt 7 1 2 = true) (v13 : P.lt 7 0 2 = true) (v14 : P.lt 7 2 3 = false) (v15 : P.sgn 0 4 = 1) (v16 : P.sgn 0 5 = 1) (v17 : P.sgn 2 4 = -1) (v18 : P.sgn 2 5 = 1) (v19 : P.sgn 2 7 = -1) (v20 : P.sgn 2 6 = -1) (v21 : P.sgn 3 5 = 1) (v22 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause258 P h v9 v10 hp v12 v13 v18 v19 v20
  · exact clause297 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v11 v14 v15 v16 v17 v18 v19 v20 v21 v22

private theorem clause302 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 3 5 = -1) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause113 P h hp v0 v2
  · exact clause115 P h hp v1 v2

private theorem clause303 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause113 P h hp v3 v4
  · exact clause247 P h v0 v1 hp v2

private theorem clause304 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause113 P h hp v5 v6
  · exact clause248 P h v0 v1 v2 hp v3 v4 v6

private theorem clause305 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause113 P h hp v4 v5
  · exact clause249 P h v0 hp v1 v2 v3

private theorem clause306 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause114 P h hp v1 v2
  · exact clause232 P h v0 hp v2

private theorem clause307 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause114 P h hp v3 v4
  · exact clause247 P h v0 v1 hp v2

private theorem clause309 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause233 P h v0 hp v2
  · exact clause115 P h hp v1 v2

private theorem clause310 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause233 P h v2 hp v4
  · exact clause247 P h v0 v1 hp v3

private theorem clause313 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 4 5 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 5 6 = true) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause296 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause247 P h v3 v4 hp v10

private theorem clause315 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 6 7 = true) (v6 : P.lt 3 5 6 = true) (v7 : P.lt 3 5 7 = true) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = true) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = 1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 5 = 1) (v21 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause301 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21
  · exact clause247 P h v4 v5 hp v16

private theorem clause316 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause53 P h v3 v4 v2 v5 hp v6 v0 v7 v1
  · exact clause42 P h hp

private theorem clause317 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause54 P h v3 v4 v2 v5 hp v6 v0 v7 v1
  · exact clause42 P h hp

private theorem clause318 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause55 P h v3 v4 v2 hp v5 v0 v6 v1
  · exact clause42 P h hp

private theorem clause319 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause57 P h v1 v2 hp v3 v0 v4
  · exact clause42 P h hp

private theorem clause320 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause58 P h v1 v2 hp v3 v0 v4
  · exact clause42 P h hp

private theorem clause321 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause102 P h v2 v0 v1 hp v3
  · exact clause42 P h hp

private theorem clause322 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause104 P h v2 v0 v1 hp v3
  · exact clause42 P h hp

private theorem clause323 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause105 P h v3 v0 v1 hp v4 v2
  · exact clause42 P h hp

private theorem clause324 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause106 P h v3 v0 v1 v2 hp v4
  · exact clause42 P h hp

private theorem clause325 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 7 1 3 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause108 P h v2 v4 v0 v1 v3 hp v5 v6
  · exact clause42 P h hp

private theorem clause326 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 1 3 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause109 P h v0 v1 v2 v3 hp v4
  · exact clause42 P h hp

private theorem clause327 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause110 P h v0 v1 v2 hp v3
  · exact clause42 P h hp

private theorem clause328 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 1 3 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause111 P h v0 v1 v2 v3 hp v4
  · exact clause42 P h hp

private theorem clause329 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause112 P h v0 v1 v4 v5 hp v6 v2 v7 v3
  · exact clause42 P h hp

private theorem clause330 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause223 P h v0 v1 v2 v3 v4 v5 hp v6 v7
  · exact clause42 P h hp

private theorem clause331 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause224 P h v0 v1 v2 v3 hp v4 v5
  · exact clause42 P h hp

private theorem clause334 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = true) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 3 1 7 = true) (v4 : P.lt 5 0 3 = true) (v5 : P.lt 7 1 3 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause227 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10
  · exact clause42 P h hp

private theorem clause335 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause228 P h v0 v1 v2 v3 v4 hp v5
  · exact clause42 P h hp

private theorem clause336 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause229 P h v0 v1 v2 v3 v4 v5 hp v6 v7
  · exact clause42 P h hp

private theorem clause337 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 1 4 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause264 P h v0 v1 hp v2
  · exact clause42 P h hp

private theorem clause338 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 4 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause265 P h v0 v1 v2 hp v3
  · exact clause42 P h hp

private theorem clause339 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 1 2 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 5 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 1 5 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause271 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9
  · exact clause42 P h hp

private theorem clause341 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 1 5 7 = true) (v3 : P.lt 3 1 7 = true) (v4 : P.lt 7 1 3 = true) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause284 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause42 P h hp

private theorem clause342 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause1 P h hp v0 v1
  · exact clause24 P h v2 v3 hp v4 v1 v0

private theorem clause344 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause1 P h hp v0 v1
  · exact clause37 P h v2 v3 v4 hp

private theorem clause345 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause25 P h v2 v3 hp v4 v1 v0
  · exact clause0 P h hp v0 v1

private theorem clause346 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause38 P h v2 v3 v4 hp
  · exact clause0 P h hp v0 v1

private theorem clause348 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause135 P h hp v2 v4 v0
  · exact clause26 P h v1 v2 hp v3

private theorem clause349 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause135 P h hp v4 v6 v2
  · exact clause27 P h v3 v4 hp v5 v1 v0

private theorem clause351 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 3 1 5 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 7 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 0 4 5
  · exact clause207 P h hp v0 v1 v2 v4 v5 v6 v7 v8
  · exact clause37 P h v2 v3 v4 hp

private theorem clause359 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause282 P h v1 hp v3 v5 v8 v9 v10 v11 v12
  · exact clause288 P h v0 hp v2 v4 v5 v6 v7 v10 v11

private theorem clause360 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause285 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause286 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause361 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 5 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause287 P h v0 hp v1 v2 v3 v4 v5 v8 v9
  · exact clause44 P h v6 v7 v8 hp

private theorem clause362 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 0 1 = false) (v6 : P.lt 7 1 2 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = 1) (v11 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause287 P h v0 hp v3 v4 v5 v6 v7 v10 v11
  · exact clause283 P h v1 v2 hp v8 v9 v10

private theorem clause363 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 7 0 1 = false) (v7 : P.lt 7 1 2 = false) (v8 : P.lt 7 1 3 = true) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 7 = 1) (v13 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 1 5 7
  · exact clause287 P h v0 hp v3 v4 v6 v7 v9 v12 v13
  · exact clause341 P h v1 v2 hp v5 v8 v10 v11 v12

private theorem clause364 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause10 P h hp v1 v0
  · exact clause147 P h hp v0 v2

private theorem clause365 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause10 P h hp v1 v0
  · exact clause235 P h hp v1 v2

private theorem clause366 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause10 P h hp v3 v2
  · exact clause290 P h v0 v1 hp v2 v4 v5 v6 v7 v8

private theorem clause367 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause10 P h hp v3 v2
  · exact clause291 P h v0 v1 hp v2 v4 v5 v6 v7 v8

private theorem clause368 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause10 P h hp v2 v1
  · exact clause292 P h v0 hp v1 v3 v4 v5 v6

private theorem clause369 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause10 P h hp v3 v2
  · exact clause298 P h v0 v1 hp v2 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause371 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 4 5 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause10 P h hp v6 v5
  · exact clause313 P h v0 v1 v2 v3 v4 hp v5 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause372 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 6 7 = true) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 3 6 7 = false) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = true) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = 1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 2 6 = -1) (v20 : P.sgn 3 5 = 1) (v21 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause10 P h hp v7 v6
  · exact clause315 P h v0 v1 v2 v3 v4 v5 hp v6 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21

private theorem clause373 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause146 P h hp v0 v2
  · exact clause9 P h hp v1 v0

private theorem clause374 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause146 P h hp v0 v2
  · exact clause235 P h hp v1 v3

private theorem clause376 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause234 P h hp v1 v3
  · exact clause147 P h hp v0 v2

private theorem clause380 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause234 P h hp v0 v2
  · exact clause306 P h hp v1 v2

private theorem clause382 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 5 2 3 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 7 = 1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause369 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14 v15
  · exact clause96 P h v12 v13 hp v2 v1

private theorem clause385 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause366 P h v0 v1 v2 v3 v6 v9 v10 hp v11
  · exact clause300 P h v4 v5 v7 v8 v9 v10 hp

private theorem clause386 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = true) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = false) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause367 P h v0 v1 v2 v3 v6 v9 v10 hp v11
  · exact clause300 P h v4 v5 v7 v8 v9 v10 hp

private theorem clause387 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause304 P h v0 v1 v2 v3 hp v5 v6
  · exact clause305 P h v0 v3 v4 hp v5 v6

private theorem clause388 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 4 5 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause368 P h v2 v5 v6 v11 v12 hp v13
  · exact clause371 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14

private theorem clause389 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 5 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 4 7 = false) (v5 : P.lt 2 6 7 = true) (v6 : P.lt 3 5 7 = true) (v7 : P.lt 3 6 7 = false) (v8 : P.lt 4 0 2 = true) (v9 : P.lt 5 1 2 = false) (v10 : P.lt 5 0 2 = false) (v11 : P.lt 7 1 2 = true) (v12 : P.lt 7 0 2 = true) (v13 : P.lt 7 2 3 = false) (v14 : P.sgn 0 4 = 1) (v15 : P.sgn 0 5 = 1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 5 = 1) (v20 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause368 P h v3 v6 v7 v17 v18 hp v19
  · exact clause372 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 hp v19 v20

private theorem clause390 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v3
  · exact clause71 P h v0 v2 hp v1 v3 v4

private theorem clause391 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v3
  · exact clause73 P h v0 v2 hp v1 v3 v4

private theorem clause392 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v3
  · exact clause74 P h v0 v2 hp v1 v3 v4

private theorem clause393 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v5
  · exact clause261 P h hp v0 v1 v2 v3 v4

private theorem clause394 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v5
  · exact clause262 P h hp v0 v1 v2 v3 v4

private theorem clause395 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 1 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v5
  · exact clause266 P h hp v0 v1 v2 v3 v4

private theorem clause396 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 1 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v5
  · exact clause268 P h hp v0 v1 v2 v3 v4

private theorem clause397 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v5
  · exact clause270 P h hp v0 v1 v2 v3 v4

private theorem clause398 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v5
  · exact clause272 P h hp v0 v1 v2 v3 v4 v6

private theorem clause399 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v3 hp v8
  · exact clause317 P h v0 v1 v2 hp v4 v5 v6 v7

private theorem clause400 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 4 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v3 hp v7
  · exact clause318 P h v0 v1 v2 hp v4 v5 v6

private theorem clause401 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 1 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v0 hp v2
  · exact clause337 P h hp v0 v1

private theorem clause402 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause70 P h v3 hp v9
  · exact clause339 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8

private theorem clause404 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause260 P h hp v0 v3
  · exact clause72 P h v0 v2 hp v1 v4 v5

private theorem clause405 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause260 P h hp v0 v3
  · exact clause75 P h v0 v2 hp v1 v4 v5

private theorem clause406 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause260 P h hp v0 v3
  · exact clause267 P h hp v0 v1 v2 v3 v4 v5

private theorem clause407 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 4 = -1) (v5 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause260 P h hp v0 v3
  · exact clause269 P h hp v0 v1 v2 v3 v4 v5

private theorem clause408 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause260 P h hp v3 v6
  · exact clause316 P h v0 v1 v2 hp v4 v5 v7 v8

private theorem clause409 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 5 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 1 2 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 1 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause260 P h hp v3 v6
  · exact clause330 P h v0 v1 v2 hp v4 v5 v7 v8

private theorem clause410 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 1 4 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause260 P h hp v0 v1
  · exact clause338 P h hp v0 v1 v2

private theorem clause411 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 5 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.lt 5 0 3 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause329 P h hp v1 v2 v3 v5 v6 v7 v8
  · exact clause321 P h v0 hp v4 v7

private theorem clause415 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 3 = false) (v6 : P.lt 7 0 3 = false) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause335 P h v0 hp v2 v3 v4 v7
  · exact clause325 P h hp v1 v3 v5 v6 v7 v8

private theorem clause416 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause336 P h hp v1 v2 v3 v4 v5 v6 v7
  · exact clause321 P h v0 hp v3 v6

private theorem clause419 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 4 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause402 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9
  · exact clause321 P h v0 hp v4 v10

private theorem clause421 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 7 1 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 4 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause402 P h v0 hp v1 v3 v4 v7 v8 v9 v10 v12
  · exact clause334 P h v0 hp v1 v2 v5 v6 v8 v9 v10 v11 v13

private theorem clause425 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 5 0 3 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 1 4 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = 1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause409 P h v0 hp v1 v2 v3 v5 v6 v8 v9
  · exact clause351 P h hp v1 v4 v6 v7 v8 v9 v10 v11

private theorem clause428 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause6 P h hp v0 v1
  · exact clause64 P h v2 v3 hp v4 v1 v0

private theorem clause429 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause6 P h hp v0 v1
  · exact clause66 P h v2 v3 hp v4

private theorem clause430 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause6 P h hp v0 v1
  · exact clause139 P h hp v3 v4 v2

private theorem clause431 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause62 P h v3 v4 hp v5 v1 v0
  · exact clause139 P h hp v4 v6 v2

private theorem clause432 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause63 P h v2 v3 hp v4 v0
  · exact clause139 P h hp v3 v5 v1

private theorem clause433 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause65 P h v2 v3 hp v4 v1 v0
  · exact clause5 P h hp v0 v1

private theorem clause434 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause137 P h hp v3 v4 v2
  · exact clause5 P h hp v0 v1

private theorem clause435 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause137 P h hp v2 v4 v0
  · exact clause66 P h v1 v2 hp v3

private theorem clause436 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause137 P h hp v4 v6 v2
  · exact clause67 P h v3 v4 hp v5 v1 v0

private theorem clause437 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause138 P h hp v3 v4 v2
  · exact clause5 P h hp v0 v1

private theorem clause438 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause138 P h hp v2 v4 v0
  · exact clause66 P h v1 v2 hp v3

private theorem clause439 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause138 P h hp v4 v6 v2
  · exact clause67 P h v3 v4 hp v5 v1 v0

private theorem clause440 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause138 P h hp v3 v5 v0
  · exact clause92 P h v0 v1 v2 v3 hp v4

private theorem clause441 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause388 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause5 P h hp v1 v2

private theorem clause442 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 7 2 3 = false) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 3 5 = 1) (v19 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 4 5
  · exact clause389 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
  · exact clause5 P h hp v2 v3

private theorem clause444 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause310 P h v0 v1 v2 v3 hp
  · exact clause307 P h v0 v1 v3 v4 hp

private theorem clause445 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause441 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp
  · exact clause307 P h v2 v3 v9 v12 hp

private theorem clause446 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 5 7 = true) (v6 : P.lt 3 6 7 = false) (v7 : P.lt 4 0 2 = true) (v8 : P.lt 5 1 2 = false) (v9 : P.lt 5 0 2 = false) (v10 : P.lt 7 1 2 = true) (v11 : P.lt 7 0 2 = true) (v12 : P.lt 7 2 3 = false) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause442 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 hp
  · exact clause307 P h v3 v4 v15 v18 hp

private theorem clause447 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 5 1 2 = false) (v6 : P.lt 5 0 2 = true) (v7 : P.lt 5 2 3 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 7 = 1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause382 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 hp
  · exact clause365 P h v3 v4 hp

private theorem clause449 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause302 P h v2 v3 hp
  · exact clause374 P h v0 v1 v2 hp

private theorem clause450 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause303 P h v0 v1 v4 v5 hp
  · exact clause374 P h v2 v3 v5 hp

private theorem clause452 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause387 P h v0 v1 v3 v4 v5 v6 hp
  · exact clause374 P h v2 v3 v6 hp

private theorem clause455 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause302 P h v2 v3 hp
  · exact clause376 P h v0 v1 v2 hp

private theorem clause456 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause303 P h v0 v1 v4 v5 hp
  · exact clause376 P h v2 v3 v5 hp

private theorem clause457 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause309 P h v0 v2 hp
  · exact clause380 P h v0 v1 hp

private theorem clause458 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause165 P h hp v1 v7 v8 v3 v9 v4
  · exact clause344 P h v0 hp v2 v5 v6

private theorem clause460 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause169 P h hp v3 v4 v0
  · exact clause23 P h v1 v2 v3 hp

private theorem clause461 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause169 P h hp v4 v5 v1
  · exact clause342 P h v0 hp v2 v3 v4

private theorem clause463 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause275 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause170 P h hp v4 v6 v3

private theorem clause464 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause345 P h v0 hp v2 v3 v4
  · exact clause171 P h hp v4 v5 v1

private theorem clause465 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause345 P h v0 hp v2 v3 v4
  · exact clause349 P h v0 hp v1 v2 v3 v4 v5

private theorem clause466 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause346 P h v0 hp v1 v3 v4
  · exact clause170 P h hp v5 v6 v2

private theorem clause471 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 5 1 2 = false) (v8 : P.lt 5 0 2 = false) (v9 : P.lt 7 1 2 = true) (v10 : P.lt 7 0 2 = true) (v11 : P.lt 7 0 3 = true) (v12 : P.lt 7 2 3 = false) (v13 : P.sgn 0 4 = 1) (v14 : P.sgn 0 5 = 1) (v15 : P.sgn 0 7 = -1) (v16 : P.sgn 2 4 = -1) (v17 : P.sgn 2 5 = 1) (v18 : P.sgn 2 7 = -1) (v19 : P.sgn 3 5 = 1) (v20 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause446 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v16 v17 v18 v19
  · exact clause170 P h hp v15 v20 v11

private theorem clause472 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 5 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause136 P h v0 v8 v9 v6 hp v3
  · exact clause397 P h v1 hp v2 v4 v5 v7

private theorem clause474 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause216 P h hp v0 v1 v3 v4 v5 v6 v7
  · exact clause77 P h v0 v3 hp v2 v7 v8

private theorem clause476 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 1 4 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause331 P h v0 v1 hp v3 v6 v7
  · exact clause77 P h v2 v5 hp v4 v8 v9

private theorem clause480 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause385 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause76 P h v4 v7 hp v6 v8 v9

private theorem clause481 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause386 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause76 P h v4 v7 hp v6 v8 v9

private theorem clause482 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause390 P h v0 hp v1 v4 v5
  · exact clause397 P h v0 hp v1 v2 v3 v4

private theorem clause484 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 1 3 = false) (v8 : P.lt 7 0 3 = false) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause415 P h v0 v1 hp v3 v4 v7 v8 v11 v12
  · exact clause77 P h v2 v6 hp v5 v9 v10

private theorem clause487 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 0 3 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause416 P h v0 v1 hp v4 v5 v6 v10 v11
  · exact clause397 P h v2 hp v3 v7 v8 v9

private theorem clause491 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 0 3 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 1 4 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 7 = 1) (v13 : P.sgn 2 5 = -1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause425 P h v0 v1 v2 hp v4 v5 v8 v9 v10 v11 v12 v15
  · exact clause77 P h v3 v7 hp v6 v13 v14

private theorem clause494 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 3 6 7 = false) (v5 : P.lt 5 0 2 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause447 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause77 P h v5 v8 hp v7 v11 v12

private theorem clause496 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 3 6 7 = false) (v6 : P.lt 4 0 2 = true) (v7 : P.lt 5 0 2 = false) (v8 : P.lt 7 1 2 = true) (v9 : P.lt 7 0 2 = true) (v10 : P.lt 7 0 3 = true) (v11 : P.lt 7 2 3 = false) (v12 : P.sgn 0 4 = 1) (v13 : P.sgn 0 5 = 1) (v14 : P.sgn 0 7 = -1) (v15 : P.sgn 2 4 = -1) (v16 : P.sgn 2 5 = 1) (v17 : P.sgn 2 7 = -1) (v18 : P.sgn 3 5 = 1) (v19 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause471 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19
  · exact clause404 P h v6 hp v7 v12 v15 v16

private theorem clause497 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v1 hp v3
  · exact clause120 P h v0 v2 hp

private theorem clause498 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause410 P h v1 v2 hp
  · exact clause120 P h v0 v2 hp

private theorem clause499 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v1 hp v2
  · exact clause122 P h v0 v2 hp

private theorem clause500 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause410 P h v1 v2 hp
  · exact clause122 P h v0 v3 hp

private theorem clause504 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v2 hp v6
  · exact clause281 P h v0 v1 v3 hp v4 v5 v7 v8

private theorem clause506 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause410 P h v2 v4 hp
  · exact clause319 P h v0 v1 v3 hp v5

private theorem clause507 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 3 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v2 hp v5
  · exact clause320 P h v0 v1 v3 hp v4

private theorem clause512 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 2 4 7 = false) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = false) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v5 hp v11
  · exact clause359 P h v0 v1 v2 v3 v4 v6 v7 v8 hp v9 v10 v12 v13

private theorem clause514 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 5 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v3 hp v9
  · exact clause361 P h v0 v1 v2 v4 v5 v6 hp v7 v8 v10

private theorem clause516 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 7 0 1 = false) (v7 : P.lt 7 1 2 = false) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v5 hp v11
  · exact clause362 P h v0 v1 v2 v3 v4 v6 v7 v8 hp v9 v10 v12

private theorem clause517 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 7 0 1 = false) (v8 : P.lt 7 1 2 = false) (v9 : P.lt 7 1 3 = true) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 7 = 1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v6 hp v13
  · exact clause363 P h v0 v1 v2 v3 v4 v5 v7 v8 v9 v10 hp v11 v12 v14

private theorem clause518 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 1 7 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v0 hp v4
  · exact clause395 P h v0 v1 v2 hp v3 v4

private theorem clause519 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 1 7 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v0 hp v4
  · exact clause396 P h v0 v1 v2 hp v3 v4

private theorem clause520 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v3 hp v7
  · exact clause399 P h v0 v1 v2 v3 v4 v5 hp v6 v7

private theorem clause521 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v3 hp v6
  · exact clause400 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause522 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause410 P h v0 v3 hp
  · exact clause406 P h v0 v1 v2 v3 hp v4

private theorem clause523 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause410 P h v0 v3 hp
  · exact clause407 P h v0 v1 v2 v3 hp v4

private theorem clause524 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 1 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause410 P h v3 v6 hp
  · exact clause408 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause527 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v2 hp v8
  · exact clause419 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9

private theorem clause529 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 7 1 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause401 P h v3 hp v11
  · exact clause421 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12

private theorem clause534 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause410 P h v2 v7 hp
  · exact clause476 P h v0 v1 v3 v4 v5 v6 hp v8 v9 v10

private theorem clause542 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 5 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 0 3 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 7 = 1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause410 P h v2 v8 hp
  · exact clause491 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14

private theorem clause545 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause18 P h hp v0 v1
  · exact clause164 P h v2 v4 v1 v3 hp

private theorem clause546 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause18 P h hp v1 v2
  · exact clause263 P h v0 hp v2 v3 v4

private theorem clause547 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause18 P h hp v1 v2
  · exact clause394 P h v0 hp v2 v3 v4 v5

private theorem clause548 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 1 7 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause18 P h hp v1 v2
  · exact clause519 P h v0 hp v1 v3 v4

private theorem clause549 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause18 P h hp v1 v2
  · exact clause523 P h v0 hp v1 v3 v4

private theorem clause552 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 1 3 = false) (v3 : P.lt 7 0 3 = true) : False := by
  cases hp : P.lt 7 0 1
  · exact clause19 P h hp v2 v3
  · exact clause17 P h hp v0 v1

private theorem clause553 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 1 3 = false) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause19 P h hp v1 v2
  · exact clause164 P h v3 v5 v0 v4 hp

private theorem clause554 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 1 3 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause19 P h hp v2 v3
  · exact clause394 P h v0 hp v1 v4 v5 v6

private theorem clause559 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = false) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause360 P h v0 v1 v2 hp v4 v6 v7 v8
  · exact clause263 P h v3 hp v4 v5 v6

private theorem clause561 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause393 P h v0 hp v2 v3 v4 v5
  · exact clause17 P h hp v1 v2

private theorem clause562 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause393 P h v0 hp v2 v3 v4 v6
  · exact clause519 P h v0 hp v1 v5 v6

private theorem clause563 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 1 7 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause514 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9
  · exact clause519 P h v3 hp v4 v7 v8

private theorem clause565 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = false) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 7 1 2 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause516 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11
  · exact clause519 P h v5 hp v6 v9 v10

private theorem clause566 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 1 3 4 = true) (v2 : P.lt 1 3 7 = true) (v3 : P.lt 2 5 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 3 1 7 = true) (v6 : P.lt 4 0 2 = false) (v7 : P.lt 7 1 2 = false) (v8 : P.lt 7 1 3 = true) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 7 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause517 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13
  · exact clause519 P h v6 hp v7 v11 v12

private theorem clause567 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause518 P h v0 hp v1 v3 v4
  · exact clause17 P h hp v1 v2

private theorem clause568 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause518 P h v0 hp v1 v5 v6
  · exact clause394 P h v0 hp v2 v3 v4 v6

private theorem clause572 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause522 P h v0 hp v1 v3 v4
  · exact clause17 P h hp v1 v2

private theorem clause573 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 1 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause522 P h v0 hp v1 v3 v5
  · exact clause263 P h v0 hp v2 v3 v4

private theorem clause574 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 5 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause522 P h v0 hp v2 v4 v8
  · exact clause474 P h v1 hp v2 v3 v5 v6 v7 v9 v10

private theorem clause575 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause177 P h v0 v1 v2 hp v3 v5
  · exact clause373 P h v2 hp v4

private theorem clause577 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause178 P h v0 v1 v2 hp v4 v6 v3
  · exact clause457 P h hp v5 v6

private theorem clause580 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause179 P h v0 v1 v2 hp v3 v5
  · exact clause457 P h hp v4 v5

private theorem clause581 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause180 P h v0 v1 v2 hp v4 v6 v3
  · exact clause373 P h v2 hp v5

private theorem clause582 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause181 P h v0 v1 v2 hp v4 v6 v3
  · exact clause373 P h v2 hp v5

private theorem clause584 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause182 P h v0 v1 v2 hp v3 v5
  · exact clause457 P h hp v4 v5

private theorem clause585 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause364 P h v0 hp v1
  · exact clause455 P h v0 hp v1 v2

private theorem clause586 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause364 P h v2 hp v4
  · exact clause456 P h v0 v1 v2 hp v3 v4

private theorem clause587 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause445 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11
  · exact clause444 P h v2 v3 hp v8 v11

private theorem clause588 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause449 P h v0 hp v1 v2
  · exact clause373 P h v0 hp v1

private theorem clause589 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause450 P h v0 v1 v2 hp v3 v4
  · exact clause373 P h v2 hp v4

private theorem clause591 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause452 P h v0 v1 v2 hp v3 v4 v5
  · exact clause373 P h v2 hp v5

private theorem clause593 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause480 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause457 P h hp v9 v10

private theorem clause595 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause481 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause457 P h hp v9 v10

private theorem clause596 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 3 5 7 = true) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause457 P h hp v12 v13

private theorem clause598 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 5 7 = true) (v5 : P.lt 4 0 2 = true) (v6 : P.lt 5 0 2 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.lt 7 0 3 = true) (v10 : P.lt 7 2 3 = false) (v11 : P.sgn 0 4 = 1) (v12 : P.sgn 0 5 = 1) (v13 : P.sgn 0 7 = -1) (v14 : P.sgn 2 4 = -1) (v15 : P.sgn 2 5 = 1) (v16 : P.sgn 2 7 = -1) (v17 : P.sgn 3 5 = 1) (v18 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause496 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18
  · exact clause444 P h v2 v3 hp v14 v17

private theorem clause599 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 5 = true) (v1 : P.lt 3 1 7 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v2 v3 hp
  · exact clause8 P h v0 hp v1

private theorem clause600 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v4 v5 hp
  · exact clause577 P h v0 v1 hp v2 v3 v4 v5

private theorem clause601 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v3 v4 hp
  · exact clause580 P h v0 v1 hp v2 v3 v4

private theorem clause602 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v3 v4 hp
  · exact clause584 P h v0 v1 hp v2 v3 v4

private theorem clause603 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v10 v11 hp
  · exact clause587 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10

private theorem clause605 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v8 v9 hp
  · exact clause593 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause607 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v8 v9 hp
  · exact clause595 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause608 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v11 v12 hp
  · exact clause596 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause610 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 0 5 7 = true) (v1 : P.lt 2 5 7 = true) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 5 0 2 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.lt 7 0 3 = true) (v9 : P.lt 7 2 3 = false) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 5 = 1) (v17 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause100 P h v16 v17 hp
  · exact clause598 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17

private theorem clause612 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause575 P h v0 v1 hp v2 v3 v4
  · exact clause99 P h v3 v4 hp

private theorem clause614 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause581 P h v0 v1 hp v2 v3 v4 v5
  · exact clause99 P h v4 v5 hp

private theorem clause616 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause582 P h v0 v1 hp v2 v3 v4 v5
  · exact clause99 P h v4 v5 hp

private theorem clause618 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 3 5 = -1) (v1 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause588 P h hp v0 v1
  · exact clause585 P h hp v0 v1

private theorem clause621 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause589 P h v0 v1 hp v2 v3
  · exact clause586 P h v0 v1 hp v2 v3

private theorem clause625 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause591 P h v0 v1 hp v2 v3 v4
  · exact clause99 P h v4 v5 hp

private theorem clause626 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause28 P h v2 v3 v4 hp
  · exact clause466 P h hp v0 v1 v2 v3 v4 v5

private theorem clause635 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 2 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 3 = true) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 5 = 1) (v16 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause28 P h v9 v10 v11 hp
  · exact clause610 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause637 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.lt 5 0 3 = false) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.lt 7 0 3 = false) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 7 = 1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause458 P h hp v1 v4 v7 v8 v9 v10 v11 v13 v15
  · exact clause608 P h hp v0 v2 v3 v5 v6 v7 v10 v11 v12 v13 v14 v15

private theorem clause639 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 0 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 7 = -1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause461 P h hp v7 v8 v9 v10 v15
  · exact clause512 P h hp v0 v1 v2 v3 v4 v5 v6 v10 v11 v12 v13 v14 v15

private theorem clause640 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 5 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause461 P h hp v4 v5 v6 v7 v12
  · exact clause563 P h hp v0 v1 v2 v3 v7 v8 v9 v10 v11

private theorem clause641 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 7 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause461 P h hp v6 v7 v8 v9 v14
  · exact clause565 P h hp v0 v1 v2 v3 v4 v5 v9 v10 v11 v12 v13

private theorem clause642 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 1 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 7 1 2 = false) (v7 : P.lt 7 1 3 = true) (v8 : P.lt 7 0 3 = false) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 1 7 = 1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause461 P h hp v8 v9 v10 v11 v16
  · exact clause566 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v11 v12 v13 v14 v15

private theorem clause651 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause559 P h hp v0 v1 v2 v3 v5 v7 v8 v9
  · exact clause464 P h hp v4 v5 v6 v7 v10

private theorem clause652 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause559 P h hp v0 v1 v2 v4 v5 v7 v8 v9
  · exact clause465 P h hp v3 v5 v6 v7 v10

private theorem clause654 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 5 7
  · exact clause559 P h hp v0 v2 v3 v4 v6 v8 v9 v12
  · exact clause603 P h hp v0 v1 v2 v5 v7 v8 v10 v11 v12 v13 v14

private theorem clause659 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause411 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause599 P h hp v2 v6 v7

private theorem clause663 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause472 P h hp v1 v2 v4 v5 v6 v7 v8 v9 v10
  · exact clause527 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v10

private theorem clause665 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 0 3 = true) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 7 1 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause472 P h hp v2 v3 v5 v7 v8 v9 v11 v12 v13
  · exact clause529 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9 v10 v11 v13

private theorem clause666 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause472 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause599 P h hp v0 v9 v10

private theorem clause672 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause542 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause534 P h v0 hp v1 v2 v4 v5 v6 v7 v9 v11 v12

private theorem clause676 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause22 P h v2 v3 hp
  · exact clause326 P h v0 v1 hp v3 v4

private theorem clause677 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause22 P h v3 v4 hp
  · exact clause506 P h v0 v1 v2 hp v5 v6

private theorem clause678 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause22 P h v3 v4 hp
  · exact clause507 P h v0 v1 v2 hp v5 v6

private theorem clause679 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause22 P h v4 v5 hp
  · exact clause520 P h v0 v1 v2 v3 v4 hp v6 v7

private theorem clause680 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause22 P h v4 v5 hp
  · exact clause524 P h v0 v1 v2 v3 v4 hp v6 v7

private theorem clause682 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause173 P h v2 v1 v8 v9 v5 v6 v4 hp
  · exact clause507 P h v0 v2 v3 hp v6 v7

private theorem clause683 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause328 P h v0 v1 hp v4 v7
  · exact clause172 P h v2 v6 v7 v4 v5 v3 hp

private theorem clause684 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause328 P h v0 v1 hp v4 v7
  · exact clause507 P h v0 v2 v3 hp v5 v6

private theorem clause685 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 3 1 7 = true) (v5 : P.lt 4 0 2 = false) (v6 : P.lt 7 1 2 = false) (v7 : P.lt 7 0 3 = false) (v8 : P.lt 7 2 3 = true) (v9 : P.sgn 0 4 = -1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 1 7 = 1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause328 P h v0 v1 hp v8 v16
  · exact clause642 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause688 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.lt 7 0 3 = false) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause484 P h v0 v1 v4 v5 v6 v7 v8 hp v9 v12 v13 v14 v15
  · exact clause506 P h v0 v2 v3 hp v10 v11

private theorem clause689 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 0 3 = true) (v6 : P.lt 5 2 3 = false) (v7 : P.lt 7 1 2 = true) (v8 : P.lt 7 0 2 = true) (v9 : P.lt 7 0 3 = false) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 5 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause484 P h v0 v1 v4 v5 v6 v7 v8 hp v9 v12 v13 v14 v15
  · exact clause524 P h v0 v1 v2 v3 v7 hp v10 v11

private theorem clause691 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause552 P h v3 v4 hp v5
  · exact clause506 P h v0 v1 v2 hp v6 v7

private theorem clause694 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause552 P h v4 v5 hp v6
  · exact clause524 P h v0 v1 v2 v3 v4 hp v7 v8

private theorem clause697 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause553 P h v3 hp v4 v6 v7 v8
  · exact clause506 P h v0 v1 v2 hp v5 v7

private theorem clause700 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 3 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause553 P h v5 hp v6 v8 v9 v10
  · exact clause524 P h v0 v1 v2 v3 v4 hp v7 v9

private theorem clause701 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause554 P h v2 v3 hp v4 v5 v6 v7
  · exact clause324 P h v0 v1 hp v4 v8

private theorem clause702 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause554 P h v2 v3 hp v4 v5 v6 v8
  · exact clause507 P h v0 v1 v2 hp v7 v8

private theorem clause703 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause554 P h v3 v5 hp v6 v7 v8 v10
  · exact clause520 P h v0 v1 v2 v3 v4 hp v9 v10

private theorem clause710 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.lt 5 0 3 = true) (v5 : P.lt 5 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause665 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12
  · exact clause507 P h v0 v1 v2 hp v9 v10

private theorem clause711 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause15 P h hp v1 v0
  · exact clause127 P h v2 v4 v3 hp

private theorem clause713 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 5 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause15 P h hp v2 v1
  · exact clause574 P h v0 hp v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause714 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause15 P h hp v3 v2
  · exact clause605 P h v0 v1 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause717 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 3 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.lt 7 0 3 = false) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause15 P h hp v5 v4
  · exact clause688 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause718 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 3 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.lt 7 0 3 = false) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause15 P h hp v5 v4
  · exact clause689 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause722 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 5 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause129 P h v6 v12 v1 v10 hp v2
  · exact clause574 P h v0 hp v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause723 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause129 P h v6 v9 v2 v7 hp v3
  · exact clause605 P h v0 v1 hp v3 v4 v5 v7 v8 v9 v10

private theorem clause724 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause129 P h v9 v13 v3 v11 hp v4
  · exact clause637 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause726 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause129 P h v7 v12 v2 v10 hp v3
  · exact clause672 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause732 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause130 P h v6 v9 v2 v7 hp
  · exact clause607 P h v0 v1 hp v3 v4 v5 v7 v8 v9 v10

private theorem clause735 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 1 5 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause398 P h v0 hp v1 v2 v3 v4 v5
  · exact clause127 P h v2 v6 v5 hp

private theorem clause738 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause482 P h v2 hp v6 v7 v8 v9
  · exact clause605 P h v0 v1 hp v3 v4 v5 v9 v10 v11 v12

private theorem clause739 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause482 P h v2 hp v6 v7 v8 v9
  · exact clause607 P h v0 v1 hp v3 v4 v5 v9 v10 v11 v12

private theorem clause740 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause487 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v10 v11
  · exact clause127 P h v7 v10 v9 hp

private theorem clause741 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 0 3 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 7 1 2 = true) (v7 : P.lt 7 0 2 = true) (v8 : P.lt 7 0 3 = true) (v9 : P.lt 7 2 3 = false) (v10 : P.sgn 0 4 = 1) (v11 : P.sgn 0 5 = 1) (v12 : P.sgn 0 7 = -1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 2 5 = 1) (v15 : P.sgn 2 7 = -1) (v16 : P.sgn 3 5 = 1) (v17 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause635 P h v0 v1 v2 v3 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause14 P h hp v5 v4

private theorem clause742 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause663 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause14 P h hp v3 v2

private theorem clause744 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 3 1 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause666 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause127 P h v4 v8 v7 hp

private theorem clause747 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 3 1 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause710 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause127 P h v6 v11 v10 hp

private theorem clause749 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause600 P h v0 hp v5 v7 v8 v9
  · exact clause714 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9

private theorem clause750 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause600 P h v0 hp v5 v8 v9 v10
  · exact clause723 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9 v10

private theorem clause751 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause600 P h v0 hp v5 v8 v9 v10
  · exact clause732 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9 v10

private theorem clause752 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause600 P h v0 hp v5 v10 v11 v12
  · exact clause738 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9 v10 v11 v12

private theorem clause753 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause600 P h v0 hp v5 v10 v11 v12
  · exact clause739 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9 v10 v11 v12

private theorem clause758 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause602 P h v0 hp v8 v9 v10
  · exact clause652 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause759 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause602 P h v0 hp v11 v12 v13
  · exact clause654 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause760 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 3 = true) (v8 : P.lt 7 2 3 = false) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 5 = 1) (v11 : P.sgn 0 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 5 = 1) (v16 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause602 P h v0 hp v14 v15 v16
  · exact clause741 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16

private theorem clause765 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause612 P h v1 hp v13 v14 v15
  · exact clause639 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v15

private theorem clause769 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause614 P h v0 hp v4 v9 v10 v11
  · exact clause651 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v11

private theorem clause777 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 5 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause616 P h v0 hp v4 v11 v12 v13
  · exact clause640 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v13

private theorem clause778 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 7 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause616 P h v2 hp v6 v13 v14 v15
  · exact clause641 P h v0 v1 v2 hp v3 v4 v5 v7 v8 v9 v10 v11 v12 v13 v15

private theorem clause784 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 3 1 7 = true) (v4 : P.lt 4 0 2 = false) (v5 : P.lt 7 1 2 = false) (v6 : P.lt 7 0 3 = false) (v7 : P.lt 7 2 3 = true) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 7 = 1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause616 P h v2 hp v7 v14 v15 v16
  · exact clause685 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v16

private theorem clause786 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause625 P h v0 hp v1 v2 v3 v4
  · exact clause621 P h v0 hp v1 v3

private theorem clause787 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause724 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause601 P h v0 hp v11 v12 v13

private theorem clause788 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause69 P h v1 v2 v3 hp
  · exact clause176 P h hp v3 v4 v0

private theorem clause789 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause69 P h v2 v3 v4 hp
  · exact clause430 P h v0 hp v1 v3 v5

private theorem clause790 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 3 1 7 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause90 P h v3 v5 v6 hp
  · exact clause278 P h v0 v1 hp v2 v3 v4 v6 v7

private theorem clause791 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause90 P h v1 v2 v4 hp
  · exact clause429 P h v0 hp v2 v3 v4

private theorem clause799 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause174 P h hp v3 v4 v0
  · exact clause61 P h v1 v2 v3 hp

private theorem clause800 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause174 P h hp v2 v3 v0
  · exact clause88 P h v0 v1 v2 hp

private theorem clause801 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause174 P h hp v4 v5 v1
  · exact clause428 P h v0 hp v2 v3 v4

private theorem clause802 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause175 P h hp v2 v3 v0
  · exact clause87 P h v0 v1 v2 hp

private theorem clause806 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause431 P h v0 hp v1 v2 v3 v4 v5
  · exact clause428 P h v0 hp v2 v3 v4

private theorem clause807 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause433 P h v0 hp v2 v3 v4
  · exact clause176 P h hp v4 v5 v1

private theorem clause808 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause433 P h v0 hp v2 v3 v4
  · exact clause436 P h v0 hp v1 v2 v3 v4 v5

private theorem clause809 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause433 P h v0 hp v2 v3 v4
  · exact clause439 P h v0 hp v1 v2 v3 v4 v5

private theorem clause810 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause434 P h v0 hp v1 v3 v5
  · exact clause61 P h v2 v3 v4 hp

private theorem clause812 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause437 P h v0 hp v1 v3 v5
  · exact clause61 P h v2 v3 v4 hp

private theorem clause814 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause504 P h v0 hp v1 v2 v4 v5 v6 v7 v8
  · exact clause176 P h hp v7 v8 v3

private theorem clause818 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause759 P h v0 hp v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause432 P h hp v2 v9 v10 v11 v12

private theorem clause819 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 3 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 5 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause760 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause432 P h hp v3 v11 v12 v13 v14

private theorem clause823 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause765 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause176 P h hp v13 v15 v6

private theorem clause828 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause786 P h hp v1 v2 v3 v4
  · exact clause87 P h v0 v1 v2 hp

private theorem clause829 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause787 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13
  · exact clause61 P h v9 v10 v11 hp

private theorem clause832 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 7 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause323 P h v0 v1 hp v5 v15
  · exact clause784 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause834 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause463 P h v0 v1 hp v5 v7 v8 v9
  · exact clause691 P h v0 hp v2 v3 v4 v5 v6 v8

private theorem clause835 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause463 P h v0 v1 hp v4 v6 v7 v9
  · exact clause697 P h v0 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause836 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause659 P h v0 v1 hp v3 v4 v6 v9 v10
  · exact clause521 P h v0 v1 hp v2 v5 v7 v8

private theorem clause837 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause679 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause678 P h v0 hp v2 v3 v4 v5 v6

private theorem clause838 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause680 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause677 P h v0 hp v2 v3 v4 v5 v6

private theorem clause839 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause683 P h v0 v1 hp v3 v4 v5 v7 v8
  · exact clause684 P h v0 v1 hp v2 v4 v5 v6 v8

private theorem clause841 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause694 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause691 P h v0 hp v2 v3 v4 v5 v6 v7

private theorem clause843 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause700 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause697 P h v0 hp v2 v4 v5 v6 v7 v8 v9

private theorem clause844 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause703 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause702 P h v0 hp v2 v4 v5 v6 v7 v8 v9

private theorem clause848 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause718 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause717 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause853 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause744 P h hp v1 v3 v4 v5 v6 v8 v9 v10 v11
  · exact clause747 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause860 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause790 P h v0 v1 hp v4 v5 v6 v7 v8
  · exact clause521 P h v0 v1 hp v2 v3 v5 v6

private theorem clause861 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause790 P h v0 v1 hp v4 v5 v6 v7 v8
  · exact clause682 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause864 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause35 P h hp v0 v1
  · exact clause131 P h v1 v3 hp v2

private theorem clause868 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 5 2 3 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 5 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause35 P h hp v5 v6
  · exact clause751 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9 v10

private theorem clause869 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause36 P h hp v0 v1
  · exact clause348 P h hp v0 v1 v2 v3

private theorem clause872 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause36 P h hp v3 v4
  · exact clause758 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause874 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause36 P h hp v7 v8
  · exact clause848 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v9 v10 v11 v12 v13

private theorem clause877 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 5 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 5 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause722 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause713 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause878 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 7 = 1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause726 P h v0 v1 hp v2 v3 v4 v6 v7 v9 v10 v11 v12 v13
  · exact clause626 P h hp v5 v6 v7 v8 v14

private theorem clause882 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause740 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause711 P h hp v3 v6 v8 v9

private theorem clause883 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause742 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9
  · exact clause853 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause884 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 5 2 3 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause750 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause749 P h v0 hp v1 v2 v3 v4 v6 v7 v8 v9

private theorem clause886 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause819 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause131 P h v8 v13 hp v11

private theorem clause887 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 7 1 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = -1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 5 = 1) (v16 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause829 P h v2 hp v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15 v16
  · exact clause848 P h v0 v1 v3 hp v4 v5 v6 v7 v8 v11 v13 v14 v15 v16

private theorem clause889 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause836 P h v0 v1 v2 hp v3 v4 v5 v7 v8 v10 v11
  · exact clause711 P h hp v3 v6 v9 v10

private theorem clause904 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 5 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause883 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9
  · exact clause735 P h v1 v3 v4 hp v6 v7 v8

private theorem clause905 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 7 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause778 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14
  · exact clause777 P h v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14

private theorem clause906 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 7 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause832 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14
  · exact clause777 P h v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14

private theorem clause908 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause823 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14
  · exact clause814 P h v0 v2 v3 v6 hp v10 v11 v12 v14

private theorem clause912 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 2 3 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 5 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause878 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13
  · exact clause877 P h v1 v2 v3 v4 v6 v7 v8 hp v9 v10 v11 v12

private theorem clause913 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause86 P h hp v1 v2
  · exact clause128 P h v0 v3 v2 hp

private theorem clause914 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause86 P h hp v1 v2
  · exact clause806 P h v0 hp v1 v2 v3 v4

private theorem clause915 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause86 P h hp v8 v9
  · exact clause818 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause917 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 5 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause86 P h hp v9 v10
  · exact clause886 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause922 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause435 P h hp v0 v1 v2 v3
  · exact clause438 P h hp v0 v1 v2 v3

private theorem clause923 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause752 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause753 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause924 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause808 P h v0 hp v1 v2 v3 v4
  · exact clause809 P h v0 hp v1 v2 v3 v4

private theorem clause926 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause810 P h v0 hp v1 v2 v3 v4
  · exact clause812 P h v0 hp v1 v2 v3 v4

private theorem clause930 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause874 P h v0 v1 v2 hp v3 v4 v5 v7 v8 v9 v11 v12 v13 v14
  · exact clause440 P h hp v6 v10 v11 v12 v13

private theorem clause931 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause882 P h v0 v1 v3 hp v4 v5 v6 v7 v8 v10 v11
  · exact clause789 P h v2 hp v7 v8 v9 v10

private theorem clause932 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 5 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause882 P h v0 v1 v2 hp v3 v4 v5 v7 v8 v9 v10
  · exact clause904 P h v0 v2 hp v4 v5 v6 v7 v8 v9 v10

private theorem clause933 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause884 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9
  · exact clause868 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause934 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 3 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 5 = -1) (v14 : P.sgn 2 7 = -1) (v15 : P.sgn 3 5 = 1) (v16 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause887 P h v0 v1 v2 v3 hp v4 v5 v6 v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause440 P h hp v7 v12 v13 v14 v15

private theorem clause936 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause889 P h v0 v1 v3 hp v4 v5 v6 v7 v8 v9 v11 v12
  · exact clause789 P h v2 hp v8 v9 v10 v11

private theorem clause937 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 5 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause889 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9 v10 v11
  · exact clause904 P h v0 v2 hp v5 v6 v7 v8 v9 v10 v11

private theorem clause938 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 5 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause912 P h v0 v1 hp v2 v3 v4 v6 v7 v8 v9 v11 v12 v13 v14
  · exact clause440 P h hp v5 v10 v11 v12 v13

private theorem clause939 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause68 P h v2 hp v3 v0
  · exact clause791 P h v0 v1 v2 hp v3

private theorem clause940 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause801 P h v0 v1 v2 hp v3 v4
  · exact clause799 P h v1 v2 hp v3 v4

private theorem clause941 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause913 P h v1 v2 hp v4
  · exact clause799 P h v0 v2 hp v3 v5

private theorem clause942 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause788 P h v1 v2 hp v3 v4
  · exact clause807 P h v0 v1 v2 hp v3 v4

private theorem clause945 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause864 P h v0 v1 hp v4
  · exact clause922 P h v2 hp v3 v4

private theorem clause946 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause932 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v9 v10
  · exact clause922 P h v7 hp v8 v9

private theorem clause947 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause937 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v10 v11
  · exact clause922 P h v8 hp v9 v10

private theorem clause948 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 3 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 5 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause931 P h v0 v1 v2 v3 v6 v8 v9 v10 hp v11 v12 v13
  · exact clause923 P h v2 v3 v4 v5 v7 v8 v9 v10 hp v11 v12 v13

private theorem clause949 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause936 P h v0 v1 v2 v3 v4 v6 v8 v9 v10 hp v11 v12 v13
  · exact clause923 P h v2 v3 v4 v5 v6 v7 v8 v10 hp v11 v12 v13

private theorem clause950 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause864 P h v1 v2 hp v5
  · exact clause924 P h v0 v3 hp v4 v5

private theorem clause951 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause932 P h v0 v1 v3 v4 v5 v6 v7 v8 hp v10 v11
  · exact clause924 P h v2 v8 hp v9 v10

private theorem clause952 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = true) (v3 : P.lt 4 0 2 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause937 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 hp v11 v12
  · exact clause924 P h v2 v9 hp v10 v11

private theorem clause953 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause915 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11
  · exact clause926 P h v0 v8 hp v9 v10

private theorem clause955 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause917 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12
  · exact clause926 P h v0 v9 hp v10 v11

private theorem clause958 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 3 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = -1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause914 P h v2 v11 hp v12 v13
  · exact clause930 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14

private theorem clause959 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 2 5 7 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause864 P h v4 v5 hp v7
  · exact clause933 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8

private theorem clause960 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 2 5 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 3 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 5 = 1) (v10 : P.sgn 0 7 = 1) (v11 : P.sgn 1 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause914 P h v2 v12 hp v13 v14
  · exact clause934 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15

private theorem clause961 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 2 5 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 1 7 = 1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause914 P h v1 v11 hp v12 v13
  · exact clause938 P h v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14

private theorem clause963 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause908 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause942 P h hp v5 v10 v11 v13

private theorem clause968 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause939 P h hp v5 v10 v11
  · exact clause905 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause969 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause939 P h hp v5 v10 v11
  · exact clause906 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause970 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause940 P h hp v3 v8 v9 v11
  · exact clause769 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v9 v10 v11

private theorem clause972 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause948 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13
  · exact clause951 P h v0 v1 hp v2 v5 v7 v8 v9 v10 v11 v12 v13

private theorem clause973 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 5 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause949 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause952 P h v0 v1 hp v2 v3 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause974 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = -1) (v9 : P.sgn 0 7 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause958 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13 v14
  · exact clause872 P h hp v2 v4 v7 v8 v9 v10 v12 v13 v14

private theorem clause975 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause959 P h hp v0 v1 v2 v3 v4 v6 v7 v8
  · exact clause950 P h hp v3 v4 v5 v6 v7

private theorem clause976 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 5 = 1) (v9 : P.sgn 0 7 = 1) (v10 : P.sgn 1 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause960 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause953 P h hp v2 v4 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause977 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 5 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 7 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 5 7
  · exact clause961 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause955 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 v12 v13

private theorem clause978 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause963 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12
  · exact clause460 P h v4 v6 hp v7 v12

private theorem clause979 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause968 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12
  · exact clause460 P h v4 v6 hp v7 v12

private theorem clause980 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause969 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12
  · exact clause460 P h v4 v6 hp v7 v12

private theorem clause981 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause977 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12
  · exact clause869 P h v6 hp v7 v11

private theorem clause982 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause945 P h v4 hp v6 v7 v8
  · exact clause946 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9

private theorem clause983 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause945 P h v5 hp v7 v8 v9
  · exact clause947 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10

private theorem clause986 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause941 P h v3 hp v7 v8 v9 v10
  · exact clause970 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10

private theorem clause987 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause975 P h v3 v4 v6 v7 hp v9 v10 v11 v12
  · exact clause972 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12

private theorem clause988 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause975 P h v3 v4 v5 v6 hp v8 v9 v10 v11
  · exact clause973 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11

private theorem clause989 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause976 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13
  · exact clause974 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12 v13

private theorem clause990 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause981 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11
  · exact clause618 P h hp v11

private theorem clause991 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause982 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8
  · exact clause618 P h hp v8

private theorem clause992 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause983 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9
  · exact clause618 P h hp v9

private theorem clause993 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause987 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11
  · exact clause618 P h hp v11

private theorem clause994 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause988 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10
  · exact clause618 P h hp v10

private theorem clause995 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 1 7 = -1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause989 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12
  · exact clause618 P h hp v12

private theorem clause996 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause101 P h hp v3
  · exact clause828 P h v0 v1 v2 hp v3

private theorem clause997 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause101 P h hp v11
  · exact clause978 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11

private theorem clause998 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause101 P h hp v11
  · exact clause979 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11

private theorem clause999 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause101 P h hp v11
  · exact clause980 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11

private theorem clause1002 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause101 P h hp v9
  · exact clause986 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9

private theorem clause1003 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause162 P h hp v4 v3 v0
  · exact clause39 P h v1 v2 hp

private theorem clause1004 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause547 P h v0 v1 v2 v4 hp v5
  · exact clause39 P h v3 v4 hp

private theorem clause1005 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause561 P h v0 v1 v2 v4 hp v5
  · exact clause39 P h v3 v4 hp

private theorem clause1006 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause562 P h v0 v1 v2 v4 hp v5 v6
  · exact clause39 P h v3 v4 hp

private theorem clause1007 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause568 P h v0 v1 v2 v4 hp v5 v6
  · exact clause39 P h v3 v4 hp

private theorem clause1008 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause701 P h v0 v1 v2 v3 v4 v5 hp v6 v7
  · exact clause39 P h v4 v5 hp

private theorem clause1009 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause844 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8
  · exact clause39 P h v5 v6 hp

private theorem clause1011 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause162 P h hp v3 v2 v0
  · exact clause157 P h hp v3 v1 v2

private theorem clause1014 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause568 P h v0 v1 v2 v4 hp v5 v6
  · exact clause157 P h hp v8 v3 v7

private theorem clause1015 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause573 P h v0 v1 v2 v4 hp v5
  · exact clause157 P h hp v7 v3 v6

private theorem clause1016 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 1 7 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause995 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11
  · exact clause157 P h hp v11 v5 v10

private theorem clause1018 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause547 P h v0 v1 v2 v4 hp v5
  · exact clause158 P h hp v7 v3 v6 v2

private theorem clause1020 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause40 P h v1 v3 hp
  · exact clause159 P h hp v5 v1 v4 v0 v2

private theorem clause1021 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause40 P h v0 v2 hp
  · exact clause160 P h hp v4 v3 v1

private theorem clause1022 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause163 P h hp v4 v1 v3 v0 v2
  · exact clause160 P h hp v4 v3 v2

private theorem clause1024 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause573 P h v0 v1 v2 v4 hp v5
  · exact clause160 P h hp v7 v6 v3

private theorem clause1025 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause1002 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  · exact clause160 P h hp v8 v7 v3

private theorem clause1027 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause546 P h v0 v1 v2 v3 hp
  · exact clause161 P h hp v5 v4 v2

private theorem clause1028 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause547 P h v0 v1 v2 v3 hp v4
  · exact clause161 P h hp v6 v5 v2

private theorem clause1029 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause573 P h v0 v1 v2 v3 hp v4
  · exact clause161 P h hp v6 v5 v2

private theorem clause1031 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause546 P h v0 v1 v2 v3 hp
  · exact clause545 P h v1 v2 hp v4 v5

private theorem clause1032 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause547 P h v0 v1 v2 v3 hp v5
  · exact clause545 P h v1 v2 hp v4 v6

private theorem clause1036 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause40 P h v5 v6 hp
  · exact clause834 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause1037 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause40 P h v4 v5 hp
  · exact clause835 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8

private theorem clause1038 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 3 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause40 P h v5 v6 hp
  · exact clause843 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8

private theorem clause1039 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 7 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause40 P h v4 v6 hp
  · exact clause990 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10

private theorem clause1040 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 7 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause561 P h v1 v2 v3 v6 hp v8
  · exact clause997 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10

private theorem clause1041 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause562 P h v2 v3 v4 v7 hp v8 v9
  · exact clause998 P h v0 v1 v2 v3 v5 v6 v7 hp v8 v9 v10 v11

private theorem clause1042 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 1 3 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 3 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 1 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause562 P h v2 v3 v4 v7 hp v8 v9
  · exact clause999 P h v0 v1 v2 v3 v5 v6 v7 hp v8 v9 v10 v11

private theorem clause1044 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause327 P h v0 hp v5 v10
  · exact clause1040 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause1047 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause838 P h v0 hp v1 v2 v4 v5 v6
  · exact clause322 P h v0 hp v3 v7

private theorem clause1048 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause838 P h v0 hp v1 v2 v3 v4 v5
  · exact clause676 P h v0 hp v2 v3 v6

private theorem clause1050 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause841 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause1036 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause1052 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause860 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause837 P h v0 hp v1 v2 v3 v4 v5

private theorem clause1054 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause861 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause839 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause1055 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause992 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9
  · exact clause991 P h v0 hp v1 v3 v5 v6 v7 v8 v9

private theorem clause1057 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause994 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v10
  · exact clause993 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause1058 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause1008 P h v0 hp v1 v3 v4 v5 v7 v8
  · exact clause1009 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause1059 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 1 7 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause1016 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause322 P h v0 hp v4 v10

private theorem clause1060 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause1038 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause1037 P h v0 hp v1 v3 v4 v5 v6 v7 v8

private theorem clause1061 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 1 7 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 7
  · exact clause1041 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause1042 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause1062 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause499 P h hp v0 v2
  · exact clause497 P h hp v0 v1 v2

private theorem clause1064 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause499 P h hp v0 v7
  · exact clause1044 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause1067 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause499 P h hp v0 v4
  · exact clause1052 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause1068 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause499 P h hp v0 v4
  · exact clause1054 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause1069 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause499 P h hp v0 v6
  · exact clause1055 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause1070 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause499 P h hp v0 v7
  · exact clause1057 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause1071 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause499 P h hp v0 v6
  · exact clause1058 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause1072 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 1 7 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause499 P h hp v0 v7
  · exact clause1061 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause1073 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause500 P h hp v0 v1 v2
  · exact clause498 P h hp v0 v1

private theorem clause1074 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause1039 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause498 P h hp v0 v5

private theorem clause1075 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause1047 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause498 P h hp v0 v4

private theorem clause1076 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause1048 P h hp v0 v1 v2 v3 v4 v5
  · exact clause498 P h hp v0 v3

private theorem clause1078 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause1050 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause498 P h hp v0 v4

private theorem clause1079 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 1 7 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause1059 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause498 P h hp v0 v5

private theorem clause1080 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 3 4
  · exact clause1060 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause498 P h hp v0 v4

private theorem clause1081 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause21 P h v0 hp v1
  · exact clause89 P h hp v2 v3

private theorem clause1082 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause21 P h v0 hp v1
  · exact clause91 P h hp v2 v3

private theorem clause1086 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause800 P h hp v2 v3 v4
  · exact clause20 P h v0 hp v1

private theorem clause1087 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 1 7 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause800 P h hp v3 v4 v5
  · exact clause1067 P h v0 v1 hp v2 v3 v4 v5

private theorem clause1088 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 1 7 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause800 P h hp v3 v4 v5
  · exact clause1068 P h v0 v1 hp v2 v3 v4 v5

private theorem clause1089 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause800 P h hp v6 v7 v8
  · exact clause1072 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause1090 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause802 P h hp v2 v3 v4
  · exact clause20 P h v0 hp v1

private theorem clause1091 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause802 P h hp v3 v4 v5
  · exact clause1020 P h v0 v1 hp v2 v4 v5

private theorem clause1092 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause802 P h hp v5 v6 v7
  · exact clause1075 P h v0 v1 v2 hp v3 v4 v7

private theorem clause1095 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause996 P h hp v4 v5 v6
  · exact clause1076 P h v0 v1 hp v2 v3 v6

private theorem clause1096 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1021 P h v0 hp v1 v3 v4
  · exact clause89 P h hp v2 v3

private theorem clause1098 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1022 P h v0 v1 hp v3 v4
  · exact clause89 P h hp v2 v3

private theorem clause1102 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1024 P h v0 v1 v2 hp v4 v5 v6 v7
  · exact clause20 P h v2 hp v3

private theorem clause1104 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 7 = -1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1025 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause20 P h v1 hp v2

private theorem clause1105 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1064 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8
  · exact clause91 P h hp v6 v7

private theorem clause1106 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1069 P h v0 v1 v3 hp v4 v5 v6 v7 v8
  · exact clause20 P h v2 hp v3

private theorem clause1107 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1070 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8
  · exact clause91 P h hp v6 v7

private theorem clause1108 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1074 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8
  · exact clause89 P h hp v6 v7

private theorem clause1109 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause1079 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8
  · exact clause20 P h v2 hp v3

private theorem clause1111 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause549 P h v0 v1 v2 v3 hp
  · exact clause1031 P h v0 v1 v2 v3 hp v4

private theorem clause1112 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause548 P h v0 v1 v2 hp v4
  · exact clause1032 P h v0 v1 v2 v3 hp v4 v5

private theorem clause1114 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1007 P h v0 v1 v2 v3 v4 hp v5
  · exact clause1071 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause1115 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause572 P h v0 v1 v2 v4 hp
  · exact clause1078 P h v0 v1 v2 v3 v4 hp v5

private theorem clause1116 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1108 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause1080 P h v0 v1 v2 v3 v4 hp v6 v7

private theorem clause1118 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause567 P h v0 v1 v2 hp v3
  · exact clause1087 P h v0 v1 hp v3 v4 v5

private theorem clause1119 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1007 P h v0 v1 v2 v3 v4 hp v5
  · exact clause1087 P h v0 v1 hp v5 v6 v7

private theorem clause1121 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1006 P h v0 v1 v2 v3 v4 hp v5
  · exact clause1088 P h v0 v1 hp v5 v6 v7

private theorem clause1122 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1089 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause1088 P h v0 v1 hp v5 v6 v7

private theorem clause1123 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause572 P h v0 v1 v2 v4 hp
  · exact clause1092 P h v0 v1 v3 v4 hp v5 v6 v7

private theorem clause1124 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause572 P h v0 v1 v2 v3 hp
  · exact clause1095 P h v0 v1 v3 hp v4 v5 v6

private theorem clause1125 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1029 P h v0 v1 v2 v3 hp v5 v6
  · exact clause1095 P h v0 v1 v3 hp v4 v5 v6

private theorem clause1127 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1102 P h v0 v1 v2 v3 v4 hp v6 v7
  · exact clause1104 P h v0 v2 v3 v4 hp v5 v6 v7

private theorem clause1128 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause567 P h v0 v1 v2 hp v5
  · exact clause1105 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause1129 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1014 P h v0 v1 v2 v3 v4 hp v5 v6 v7
  · exact clause1106 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause1130 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause567 P h v0 v1 v2 hp v5
  · exact clause1107 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause1131 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause1015 P h v0 v1 v2 v3 v4 hp v6 v7
  · exact clause1109 P h v0 v1 v2 v3 v4 hp v5 v6 v7

private theorem clause1132 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause391 P h v0 hp v1 v4 v5
  · exact clause1128 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1133 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause391 P h v0 hp v1 v4 v5
  · exact clause1130 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1134 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause405 P h v0 hp v1 v3 v4 v5
  · exact clause1115 P h v0 hp v1 v2 v3 v6

private theorem clause1136 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause405 P h v0 hp v1 v3 v4 v5
  · exact clause1123 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1137 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause405 P h v0 hp v1 v2 v3 v4
  · exact clause1124 P h v0 hp v1 v2 v3 v4 v5

private theorem clause1138 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1004 P h v0 hp v1 v2 v3 v4
  · exact clause392 P h v0 hp v1 v4 v5

private theorem clause1139 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1004 P h v0 hp v1 v2 v3 v4
  · exact clause1114 P h v0 hp v1 v2 v3 v4 v5

private theorem clause1140 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1004 P h v0 hp v1 v2 v3 v4
  · exact clause1119 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1141 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1018 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause392 P h v0 hp v1 v4 v5

private theorem clause1142 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1027 P h v0 hp v1 v2 v4 v5
  · exact clause1125 P h v0 hp v1 v2 v3 v4 v5

private theorem clause1143 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1028 P h v0 hp v1 v2 v3 v4 v5
  · exact clause392 P h v0 hp v1 v3 v4

private theorem clause1144 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1111 P h v0 hp v1 v3 v5
  · exact clause1116 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1145 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1111 P h v0 hp v1 v3 v5
  · exact clause1127 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1146 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1111 P h v0 hp v1 v3 v5
  · exact clause1131 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1147 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1112 P h v0 hp v1 v3 v4 v5
  · exact clause1129 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause1148 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1121 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause1005 P h v0 hp v1 v2 v3 v4

private theorem clause1149 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause1122 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause1118 P h v0 hp v1 v4 v5 v6

private theorem clause1150 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause118 P h v2 v3 hp
  · exact clause1134 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1151 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause118 P h v2 v3 hp
  · exact clause1136 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1152 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause118 P h v1 v2 hp
  · exact clause1137 P h hp v0 v1 v2 v3 v4

private theorem clause1153 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause118 P h v1 v2 hp
  · exact clause1142 P h hp v0 v1 v2 v3 v4

private theorem clause1154 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause118 P h v2 v3 hp
  · exact clause1144 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1155 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause118 P h v2 v3 hp
  · exact clause1145 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1156 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause118 P h v2 v3 hp
  · exact clause1146 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1157 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1062 P h hp v0 v1
  · exact clause1073 P h hp v0 v1

private theorem clause1158 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1132 P h hp v0 v1 v2 v3 v4 v5
  · exact clause117 P h v2 v3 hp

private theorem clause1159 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1133 P h hp v0 v1 v2 v3 v4 v5
  · exact clause117 P h v2 v3 hp

private theorem clause1160 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1138 P h hp v0 v1 v2 v3 v4
  · exact clause117 P h v2 v3 hp

private theorem clause1161 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1139 P h hp v0 v1 v2 v3 v4
  · exact clause117 P h v2 v3 hp

private theorem clause1162 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1140 P h hp v0 v1 v2 v3 v4 v5
  · exact clause117 P h v2 v3 hp

private theorem clause1163 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1141 P h hp v0 v1 v2 v3 v4 v5
  · exact clause117 P h v2 v3 hp

private theorem clause1164 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1143 P h hp v0 v1 v2 v3 v4
  · exact clause117 P h v1 v2 hp

private theorem clause1165 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1147 P h hp v0 v1 v2 v3 v4 v5
  · exact clause117 P h v2 v3 hp

private theorem clause1166 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1148 P h hp v0 v1 v2 v3 v4 v5
  · exact clause117 P h v2 v3 hp

private theorem clause1167 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause1149 P h hp v0 v1 v2 v3 v4 v5
  · exact clause117 P h v2 v3 hp

private theorem clause1169 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1091 P h v0 v1 hp v2 v3 v4
  · exact clause116 P h hp v2

private theorem clause1170 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1096 P h v0 hp v1 v2 v3
  · exact clause116 P h hp v1

private theorem clause1171 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1150 P h v0 v1 hp v2 v3 v4
  · exact clause116 P h hp v2

private theorem clause1172 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1151 P h v0 v1 hp v2 v3 v4
  · exact clause116 P h hp v2

private theorem clause1173 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1152 P h v0 hp v1 v2 v3
  · exact clause116 P h hp v1

private theorem clause1174 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1153 P h v0 hp v1 v2 v3
  · exact clause116 P h hp v1

private theorem clause1175 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1154 P h v0 v1 hp v2 v3 v4
  · exact clause116 P h hp v2

private theorem clause1176 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1155 P h v0 v1 hp v2 v3 v4
  · exact clause116 P h hp v2

private theorem clause1177 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1156 P h v0 v1 hp v2 v3 v4
  · exact clause116 P h hp v2

private theorem clause1178 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1003 P h v0 v1 hp v3 v4

private theorem clause1179 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1158 P h v0 v1 hp v2 v3 v4

private theorem clause1180 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1159 P h v0 v1 hp v2 v3 v4

private theorem clause1182 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1160 P h v0 v1 hp v2 v3

private theorem clause1183 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1161 P h v0 v1 hp v2 v3

private theorem clause1184 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1162 P h v0 v1 hp v2 v3 v4

private theorem clause1185 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1163 P h v0 v1 hp v2 v3 v4

private theorem clause1186 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v1
  · exact clause1164 P h v0 hp v1 v2 v3

private theorem clause1187 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1165 P h v0 v1 hp v2 v3 v4

private theorem clause1188 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1166 P h v0 v1 hp v2 v3 v4

private theorem clause1189 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause1157 P h hp v2
  · exact clause1167 P h v0 v1 hp v2 v3 v4

private theorem clause1190 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1011 P h v0 hp v2 v3
  · exact clause1081 P h v0 hp v1 v2

private theorem clause1191 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1011 P h v0 hp v2 v3
  · exact clause1178 P h v0 hp v1 v2 v3

private theorem clause1192 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1086 P h v0 hp v1 v2 v3
  · exact clause1184 P h v0 hp v1 v2 v3

private theorem clause1193 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1090 P h v0 hp v1 v2 v3
  · exact clause1169 P h v0 hp v1 v2 v3

private theorem clause1194 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1098 P h v0 hp v1 v2 v3
  · exact clause1081 P h v0 hp v1 v2

private theorem clause1195 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1172 P h v0 hp v1 v2 v3
  · exact clause1171 P h v0 hp v1 v2 v3

private theorem clause1196 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1176 P h v0 hp v1 v2 v3
  · exact clause1170 P h hp v1 v2 v3

private theorem clause1197 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1177 P h v0 hp v1 v2 v3
  · exact clause1175 P h v0 hp v1 v2 v3

private theorem clause1198 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1179 P h v0 hp v1 v2 v3
  · exact clause1082 P h v0 hp v1 v2

private theorem clause1199 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1180 P h v0 hp v1 v2 v3
  · exact clause1082 P h v0 hp v1 v2

private theorem clause1200 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1185 P h v0 hp v1 v2 v3
  · exact clause1182 P h v0 hp v1 v2

private theorem clause1201 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1187 P h v0 hp v1 v2 v3
  · exact clause1183 P h v0 hp v1 v3

private theorem clause1202 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause1189 P h v0 hp v1 v2 v3
  · exact clause1188 P h v0 hp v1 v2 v3

private theorem clause1203 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1173 P h hp v0 v1 v2
  · exact clause1174 P h hp v0 v1 v2

private theorem clause1204 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1190 P h hp v0 v1 v2
  · exact clause1197 P h hp v0 v1 v2

private theorem clause1205 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1191 P h hp v0 v1 v2
  · exact clause1201 P h hp v0 v1 v2

private theorem clause1206 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1194 P h hp v0 v1 v2
  · exact clause1196 P h hp v0 v1 v2

private theorem clause1207 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1195 P h hp v0 v1 v2
  · exact clause1193 P h hp v0 v1 v2

private theorem clause1208 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1198 P h hp v0 v1 v2
  · exact clause1186 P h hp v0 v1 v2

private theorem clause1209 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1199 P h hp v0 v1 v2
  · exact clause1200 P h hp v0 v1 v2

private theorem clause1210 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 4 = 1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause1202 P h hp v0 v1 v2
  · exact clause1192 P h hp v0 v1 v2

private theorem clause1211 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause1208 P h hp v0 v1
  · exact clause1203 P h hp v0 v1

private theorem clause1212 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause1205 P h hp v0 v1
  · exact clause1204 P h hp v0 v1

private theorem clause1213 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause1210 P h hp v0 v1
  · exact clause1206 P h hp v0 v1

private theorem clause1214 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause1209 P h hp v0 v1
  · exact clause1207 P h hp v0 v1

private theorem clause1215 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause1214 P h hp v0
  · exact clause1212 P h hp v0

private theorem clause1216 (P : Pattern sevenVertex3) (h : Satisfies P) (v0 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause1211 P h hp v0
  · exact clause1213 P h hp v0

private theorem clause1217 (P : Pattern sevenVertex3) (h : Satisfies P)  : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause1216 P h hp
  · exact clause1215 P h hp

theorem seven_vertex_case_3 (P : Pattern sevenVertex3) : ¬ Satisfies P := by
  intro h
  exact clause1217 P h
theorem seven_vertex_entry_3 : (instances 7)[3]? =
    some ("dumbbell_3_3_2_rot1", sevenVertex3) := rfl

end Thrackle

#print axioms Thrackle.seven_vertex_case_3
#print axioms Thrackle.seven_vertex_entry_3
