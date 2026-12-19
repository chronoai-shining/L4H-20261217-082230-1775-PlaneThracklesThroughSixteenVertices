import SevenVertexSupport
namespace Thrackle
def sevenVertex7 : Inst := ⟨7, #[(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 1)], [(0, [0, 2, 5]), (1, [1, 7, 4])]⟩
open SevenVertexSupport

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 0 3 7 = true) : False := by
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 7 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 0 4 7 = true) : False := by
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 7 6 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 6 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 1 7 = true) : False := by
  have rev0 := P.not_lt 2 1 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 1 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 7 6 1 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 4 7 = true) : False := by
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 7 6 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 3 1 5 = false) (v2 : P.lt 3 0 5 = true) : False := by
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 0 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 5 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 3 0 7 = true) : False := by
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 2 5 = true) (v2 : P.lt 4 0 5 = false) : False := by
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 2 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 4 5 6 = true) (v2 : P.lt 4 0 6 = false) : False := by
  have rev0 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 5 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause8 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 4 0 6 = true) : False := by
  have rev0 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 6 5 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause9 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 4 2 6 = true) : False := by
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 6 5 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause10 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 4 = true) (v1 : P.lt 5 4 7 = true) (v2 : P.lt 5 1 7 = false) : False := by
  have rev0 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 1 4 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause11 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = false) (v1 : P.lt 5 4 7 = false) (v2 : P.lt 5 3 7 = true) : False := by
  have rev0 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 7 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause12 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause13 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 1 4 = false) (v2 : P.lt 6 0 4 = true) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 4 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause14 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 5 = false) (v2 : P.lt 7 0 5 = true) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 5 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause15 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 3 = false) (v1 : P.lt 7 3 5 = false) (v2 : P.lt 7 0 5 = true) : False := by
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 5 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause16 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.lt 7 3 5 = false) (v2 : P.lt 7 2 5 = true) : False := by
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 5 3 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause17 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 7 = -1) (v2 : P.lt 0 4 7 = false) : False := by
  have h88 := h.k1 0 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause18 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = 1) (v4 : P.lt 0 3 4 = true) : False := by
  have h89 := k2Parity P 0 1 3 1 4 2 3 <|
    h.k2 0 (by decide) 1 3 1 4 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 0 3 (by decide)
  have rev4 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have equation := h89
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause19 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = -1) : False := by
  have h89 := k2Parity P 0 1 3 1 4 2 3 <|
    h.k2 0 (by decide) 1 3 1 4 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 0 3 (by decide)
  have equation := h89
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause20 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = 1) : False := by
  have h89 := k2Parity P 0 1 3 1 4 2 3 <|
    h.k2 0 (by decide) 1 3 1 4 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 0 3 (by decide)
  have equation := h89
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause21 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) (v3 : P.lt 0 3 4 = false) : False := by
  have h90 := k2Parity P 0 1 4 1 4 3 4 <|
    h.k2 0 (by decide) 1 4 1 4 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have rev3 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have equation := h90
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause22 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = 1) (v3 : P.lt 0 3 4 = false) : False := by
  have h90 := k2Parity P 0 1 4 1 4 3 4 <|
    h.k2 0 (by decide) 1 4 1 4 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have rev3 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have equation := h90
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause23 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = 1) : False := by
  have h90 := k2Parity P 0 1 4 1 4 3 4 <|
    h.k2 0 (by decide) 1 4 1 4 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have equation := h90
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause24 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = -1) : False := by
  have h90 := k2Parity P 0 1 4 1 4 3 4 <|
    h.k2 0 (by decide) 1 4 1 4 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have equation := h90
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause25 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) : False := by
  have h93 := k2Parity P 0 1 3 1 7 2 3 <|
    h.k2 0 (by decide) 1 3 1 7 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.sgn_anti 0 3 (by decide)
  have equation := h93
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause26 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = true) (v3 : P.lt 3 0 7 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) : False := by
  have h93 := k2Parity P 0 1 3 1 7 2 3 <|
    h.k2 0 (by decide) 1 3 1 7 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 3 (by decide)
  have equation := h93
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause27 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.lt 0 6 7 = false) : False := by
  have h95 := k2Parity P 0 1 5 1 7 5 6 <|
    h.k2 0 (by decide) 1 5 1 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have rev4 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause28 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.lt 3 0 7 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.lt 0 3 7 = false) (v6 : P.lt 0 4 7 = true) : False := by
  have h98 := k2Parity P 0 1 4 4 7 3 4 <|
    h.k2 0 (by decide) 1 4 4 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.sgn_anti 0 3 (by decide)
  have rev5 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := h98
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause29 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 3 = true) (v1 : P.lt 3 0 7 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.lt 0 3 7 = false) (v6 : P.lt 0 4 7 = false) : False := by
  have h98 := k2Parity P 0 1 4 4 7 3 4 <|
    h.k2 0 (by decide) 1 4 4 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.sgn_anti 0 3 (by decide)
  have rev5 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := h98
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause30 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.lt 0 4 7 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.lt 0 4 6 = true) (v8 : P.lt 0 6 7 = false) : False := by
  have h99 := k2Parity P 0 1 5 4 7 5 6 <|
    h.k2 0 (by decide) 1 5 4 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have rev7 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev8 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h99
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7, ← rev8, v8] at equation

private theorem clause31 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.lt 0 6 7 = false) : False := by
  have h99 := k2Parity P 0 1 5 4 7 5 6 <|
    h.k2 0 (by decide) 1 5 4 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have rev6 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h99
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause32 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 0 4 = 1) : False := by
  have h101 := k2Parity P 0 3 4 2 3 3 4 <|
    h.k2 0 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause33 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 0 4 = -1) : False := by
  have h101 := k2Parity P 0 3 4 2 3 3 4 <|
    h.k2 0 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause34 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 0 4 = -1) (v3 : P.lt 0 3 4 = false) : False := by
  have h101 := k2Parity P 0 3 4 2 3 3 4 <|
    h.k2 0 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have equation := h101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause35 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 0 4 = 1) (v3 : P.lt 0 3 4 = false) : False := by
  have h101 := k2Parity P 0 3 4 2 3 3 4 <|
    h.k2 0 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have equation := h101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause36 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 3 0 5 = false) (v2 : P.lt 3 0 6 = true) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 0 6 = 1) : False := by
  have h102 := k2Parity P 0 3 5 2 3 5 6 <|
    h.k2 0 (by decide) 3 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 0 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 3 (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have equation := h102
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause37 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 6 = false) (v1 : P.lt 3 0 7 = true) (v2 : P.lt 7 0 3 = false) (v3 : P.lt 4 0 6 = true) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 0 4 = 1) (v6 : P.lt 0 3 4 = false) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 0 7 = -1) : False := by
  have h105 := k2Parity P 0 4 6 3 4 6 7 <|
    h.k2 0 (by decide) 4 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 3 (by decide)
  have rev5 := P.sgn_anti 0 4 (by decide)
  have rev6 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 0 6 (by decide)
  have rev8 := P.sgn_anti 0 7 (by decide)
  have equation := h105
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, rev8, v8] at equation

private theorem clause38 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.lt 0 6 7 = false) : False := by
  have h106 := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h106
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause39 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 1 3 = -1) (v3 : P.lt 1 2 3 = false) : False := by
  have h108 := k2Parity P 1 0 3 0 2 2 3 <|
    h.k2 1 (by decide) 0 3 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause40 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 2 1 4 = true) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 1 3 = -1) (v4 : P.lt 1 2 3 = false) : False := by
  have h109 := k2Parity P 1 0 4 0 2 3 4 <|
    h.k2 1 (by decide) 0 4 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 2 (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have equation := h109
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause41 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 3 = false) (v2 : P.lt 3 1 5 = true) (v3 : P.lt 5 1 4 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 3 = 1) : False := by
  have h113 := k2Parity P 1 0 4 0 5 3 4 <|
    h.k2 1 (by decide) 0 4 0 5 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 5 (by decide)
  have rev5 := P.sgn_anti 1 3 (by decide)
  have equation := h113
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause42 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 3 = true) (v2 : P.lt 5 1 4 = false) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 1 3 = 1) : False := by
  have h113 := k2Parity P 1 0 4 0 5 3 4 <|
    h.k2 1 (by decide) 0 4 0 5 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 5 (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have equation := h113
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause43 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 2 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 2 1 4 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 2 1 7 = false) (v5 : P.lt 2 4 7 = true) : False := by
  have h126 := h.k1 2 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 2 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 1 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h126
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause44 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 2 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 2 1 4 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 2 1 7 = false) (v5 : P.lt 2 4 7 = false) : False := by
  have h126 := h.k1 2 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 2 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 1 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h126
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause45 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 2 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 2 1 4 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 2 1 7 = true) : False := by
  have h126 := h.k1 2 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 2 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 1 7 (by decide) (by decide) (by decide)
  have equation := h126
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause46 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 2 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 2 1 4 = false) (v3 : P.sgn 2 7 = 1) : False := by
  have h126 := h.k1 2 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 2 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have equation := h126
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause47 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have h127 := k2Parity P 2 2 1 0 1 1 4 <|
    h.k2 2 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h127
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause48 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 1 2 = 1) (v2 : P.sgn 2 4 = 1) (v3 : P.lt 2 1 4 = true) : False := by
  have h127 := k2Parity P 2 2 1 0 1 1 4 <|
    h.k2 2 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have equation := h127
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause49 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 2 7 = 1) : False := by
  have h128 := k2Parity P 2 2 1 0 1 1 7 <|
    h.k2 2 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h128
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause50 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 1 2 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  have h128 := k2Parity P 2 2 1 0 1 1 7 <|
    h.k2 2 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h128
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause51 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 1 2 3 = true) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 2 4 = 1) : False := by
  have h130 := k2Parity P 2 2 4 0 1 3 4 <|
    h.k2 2 (by decide) 2 4 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 2 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h130
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause52 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 1 2 6 = true) (v3 : P.sgn 1 2 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.lt 2 1 7 = true) : False := by
  have h132 := k2Parity P 2 2 6 0 1 6 7 <|
    h.k2 2 (by decide) 2 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 2 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have rev6 := P.not_lt 2 1 7 (by decide) (by decide) (by decide)
  have equation := h132
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause53 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.sgn 1 2 = 1) (v2 : P.sgn 2 4 = 1) (v3 : P.lt 2 1 4 = false) : False := by
  have h133 := k2Parity P 2 1 4 1 4 3 4 <|
    h.k2 2 (by decide) 1 4 1 4 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have equation := h133
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause54 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 2 1 7 = false) (v5 : P.sgn 2 4 = 1) : False := by
  have h136 := k2Parity P 2 1 4 1 7 3 4 <|
    h.k2 2 (by decide) 1 4 1 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 2 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 1 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 4 (by decide)
  have equation := h136
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause55 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 6 = false) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 1 7 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 2 1 6 = true) (v6 : P.lt 2 6 7 = true) : False := by
  have h138 := k2Parity P 2 1 6 1 7 6 7 <|
    h.k2 2 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 1 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 1 6 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h138
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause56 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 4 7 = true) : False := by
  have h139 := k2Parity P 2 1 4 4 7 3 4 <|
    h.k2 2 (by decide) 1 4 4 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause57 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 4 7 = false) : False := by
  have h139 := k2Parity P 2 1 4 4 7 3 4 <|
    h.k2 2 (by decide) 1 4 4 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h139
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause58 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 5 = false) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 7 = 1) : False := by
  have h144 := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause59 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 5 = false) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  have h144 := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause60 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 5 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 6 7 = false) : False := by
  have h144 := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause61 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 3 = -1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 3 0 5 = false) : False := by
  have h145 := h.k1 3 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 3 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 3 0 5 (by decide) (by decide) (by decide)
  have equation := h145
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause62 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 3 = 1) (v1 : P.sgn 3 5 = 1) : False := by
  have h145 := h.k1 3 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 3 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have equation := h145
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1] at equation

private theorem clause63 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 3 = 1) (v1 : P.sgn 3 7 = -1) (v2 : P.lt 3 1 7 = true) : False := by
  have h146 := h.k1 3 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 3 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := h146
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause64 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 3 = -1) (v3 : P.lt 3 0 1 = false) : False := by
  have h147 := k2Parity P 3 0 2 0 2 0 1 <|
    h.k2 3 (by decide) 0 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause65 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = true) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 3 = 1) : False := by
  have h147 := k2Parity P 3 0 2 0 2 0 1 <|
    h.k2 3 (by decide) 0 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause66 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = true) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 3 = -1) : False := by
  have h147 := k2Parity P 3 0 2 0 2 0 1 <|
    h.k2 3 (by decide) 0 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause67 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 1 2 3 = false) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = 1) (v4 : P.lt 3 0 1 = false) : False := by
  have h148 := k2Parity P 3 0 1 0 2 1 4 <|
    h.k2 3 (by decide) 0 1 0 2 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause68 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 1 2 3 = true) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = -1) : False := by
  have h148 := k2Parity P 3 0 1 0 2 1 4 <|
    h.k2 3 (by decide) 0 1 0 2 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause69 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.lt 1 2 3 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.lt 3 0 1 = false) (v7 : P.sgn 3 7 = -1) (v8 : P.lt 3 0 7 = false) : False := by
  have h149 := k2Parity P 3 0 1 0 2 1 7 <|
    h.k2 3 (by decide) 0 1 0 2 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 3 (by decide)
  have rev5 := P.sgn_anti 1 3 (by decide)
  have rev6 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 7 (by decide)
  have rev8 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause70 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = true) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 1 3 = 1) (v5 : P.lt 3 0 1 = false) (v6 : P.sgn 3 7 = -1) (v7 : P.lt 3 0 7 = false) : False := by
  have h149 := k2Parity P 3 0 1 0 2 1 7 <|
    h.k2 3 (by decide) 0 1 0 2 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 3 (by decide)
  have rev4 := P.sgn_anti 1 3 (by decide)
  have rev5 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause71 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 3 = true) (v1 : P.lt 1 3 5 = false) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.lt 3 0 5 = true) (v5 : P.sgn 1 3 = 1) (v6 : P.lt 3 1 5 = true) : False := by
  have h153 := k2Parity P 3 0 2 0 5 0 1 <|
    h.k2 3 (by decide) 0 2 0 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.not_lt 3 0 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 1 3 (by decide)
  have rev6 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have equation := h153
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause72 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 5 1 3 = true) (v2 : P.lt 1 3 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.lt 3 0 1 = false) : False := by
  have h154 := k2Parity P 3 0 1 0 5 1 4 <|
    h.k2 3 (by decide) 0 1 0 5 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.sgn_anti 1 3 (by decide)
  have rev7 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have equation := h154
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause73 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 7 0 3 = true) (v2 : P.lt 5 1 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.lt 3 0 5 = true) (v8 : P.sgn 1 3 = 1) (v9 : P.lt 3 0 1 = false) (v10 : P.sgn 3 7 = -1) (v11 : P.lt 3 0 7 = false) : False := by
  have h155 := k2Parity P 3 0 1 0 5 1 7 <|
    h.k2 3 (by decide) 0 1 0 5 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 3 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.not_lt 3 0 5 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 1 3 (by decide)
  have rev9 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev10 := P.sgn_anti 3 7 (by decide)
  have rev11 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have equation := h155
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9, rev10, v10, ← rev11, v11] at equation

private theorem clause74 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 5 7 = false) : False := by
  have h162 := k2Parity P 3 0 1 2 5 4 7 <|
    h.k2 3 (by decide) 0 1 2 5 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h162
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause75 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  have h162 := k2Parity P 3 0 1 2 5 4 7 <|
    h.k2 3 (by decide) 0 1 2 5 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h162
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause76 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 3 = true) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  have h162 := k2Parity P 3 0 1 2 5 4 7 <|
    h.k2 3 (by decide) 0 1 2 5 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h162
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause77 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 3 = -1) (v3 : P.lt 3 0 1 = false) : False := by
  have h165 := k2Parity P 3 2 1 0 1 1 4 <|
    h.k2 3 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have equation := h165
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause78 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 3 = 1) (v3 : P.lt 3 0 1 = false) : False := by
  have h165 := k2Parity P 3 2 1 0 1 1 4 <|
    h.k2 3 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have equation := h165
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause79 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 3 = -1) (v3 : P.lt 3 0 1 = true) : False := by
  have h165 := k2Parity P 3 2 1 0 1 1 4 <|
    h.k2 3 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have equation := h165
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause80 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 3 = 1) (v3 : P.lt 3 0 1 = true) : False := by
  have h165 := k2Parity P 3 2 1 0 1 1 4 <|
    h.k2 3 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have equation := h165
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause81 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 3 = 1) (v3 : P.lt 3 0 1 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 0 7 = false) (v6 : P.lt 3 1 7 = true) : False := by
  have h166 := k2Parity P 3 2 1 0 1 1 7 <|
    h.k2 3 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := h166
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause82 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = true) (v1 : P.lt 7 0 3 = true) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = 1) (v4 : P.lt 3 0 1 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 0 7 = false) (v7 : P.lt 3 1 7 = true) : False := by
  have h166 := k2Parity P 3 2 1 0 1 1 7 <|
    h.k2 3 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have rev4 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := h166
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause83 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 4 5 = -1) (v2 : P.lt 4 0 5 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.lt 4 0 2 = true) (v5 : P.lt 4 2 5 = false) : False := by
  have h177 := h.k1 4 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have equation := h177
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause84 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 4 0 2 = true) : False := by
  have h178 := k2Parity P 4 0 2 0 2 0 1 <|
    h.k2 4 (by decide) 0 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h178
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause85 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) (v3 : P.lt 4 0 2 = true) : False := by
  have h178 := k2Parity P 4 0 2 0 2 0 1 <|
    h.k2 4 (by decide) 0 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h178
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause86 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 4 0 2 = true) : False := by
  have h179 := k2Parity P 4 0 3 0 2 2 3 <|
    h.k2 4 (by decide) 0 3 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h179
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause87 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 4 0 2 = false) : False := by
  have h179 := k2Parity P 4 0 3 0 2 2 3 <|
    h.k2 4 (by decide) 0 3 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h179
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause88 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) (v3 : P.lt 4 0 2 = true) : False := by
  have h179 := k2Parity P 4 0 3 0 2 2 3 <|
    h.k2 4 (by decide) 0 3 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h179
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause89 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 4 5 = 1) (v3 : P.lt 4 0 5 = true) : False := by
  have h182 := k2Parity P 4 0 2 0 5 0 1 <|
    h.k2 4 (by decide) 0 2 0 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have rev3 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have equation := h182
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause90 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 4 5 = 1) (v3 : P.lt 4 0 5 = true) : False := by
  have h182 := k2Parity P 4 0 2 0 5 0 1 <|
    h.k2 4 (by decide) 0 2 0 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have rev3 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have equation := h182
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause91 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 4 5 = -1) (v3 : P.lt 4 0 5 = true) : False := by
  have h182 := k2Parity P 4 0 2 0 5 0 1 <|
    h.k2 4 (by decide) 0 2 0 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have rev3 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have equation := h182
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause92 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 4 5 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.lt 4 2 5 = false) : False := by
  have h183 := k2Parity P 4 0 3 0 5 2 3 <|
    h.k2 4 (by decide) 0 3 0 5 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have equation := h183
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause93 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 4 5 = -1) (v4 : P.lt 4 0 5 = false) (v5 : P.sgn 2 4 = 1) : False := by
  have h183 := k2Parity P 4 0 3 0 5 2 3 <|
    h.k2 4 (by decide) 0 3 0 5 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have rev4 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 4 (by decide)
  have equation := h183
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause94 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 4 5 = -1) (v4 : P.lt 4 0 5 = true) (v5 : P.sgn 2 4 = 1) : False := by
  have h183 := k2Parity P 4 0 3 0 5 2 3 <|
    h.k2 4 (by decide) 0 3 0 5 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have rev4 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 4 (by decide)
  have equation := h183
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause95 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 4 5 = -1) (v3 : P.lt 4 0 5 = false) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 4 5 6 = true) : False := by
  have h184 := k2Parity P 4 0 5 0 5 5 6 <|
    h.k2 4 (by decide) 0 5 0 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have rev3 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have equation := h184
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause96 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 5 = -1) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 4 0 6 = true) : False := by
  have h185 := k2Parity P 4 0 6 0 5 6 7 <|
    h.k2 4 (by decide) 0 6 0 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 5 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := h185
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause97 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 5 = -1) (v5 : P.sgn 4 6 = 1) (v6 : P.lt 4 5 6 = true) : False := by
  have h185 := k2Parity P 4 0 6 0 5 6 7 <|
    h.k2 4 (by decide) 0 6 0 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 5 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have equation := h185
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause98 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 5 = -1) (v5 : P.lt 4 0 5 = false) (v6 : P.sgn 4 6 = 1) (v7 : P.lt 4 0 6 = true) : False := by
  have h185 := k2Parity P 4 0 6 0 5 6 7 <|
    h.k2 4 (by decide) 0 6 0 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 5 (by decide)
  have rev5 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have rev7 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have equation := h185
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause99 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 4 5 = 1) (v3 : P.lt 4 2 5 = false) : False := by
  have h187 := k2Parity P 4 0 3 2 5 2 3 <|
    h.k2 4 (by decide) 0 3 2 5 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have rev3 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have equation := h187
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause100 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 2 1 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  have h190 := k2Parity P 4 2 3 0 1 2 3 <|
    h.k2 4 (by decide) 2 3 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h190
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause101 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 5 1 4 = false) (v2 : P.lt 6 1 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 5 = -1) (v5 : P.lt 4 0 5 = false) (v6 : P.sgn 4 6 = -1) : False := by
  have h191 := k2Parity P 4 2 5 0 1 5 6 <|
    h.k2 4 (by decide) 2 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 4 (by decide)
  have rev4 := P.sgn_anti 4 5 (by decide)
  have rev5 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 4 6 (by decide)
  have equation := h191
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause102 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 6 0 4 = false) (v2 : P.lt 5 1 4 = false) (v3 : P.lt 6 1 4 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 4 5 = -1) (v6 : P.lt 4 0 5 = false) (v7 : P.sgn 4 6 = -1) : False := by
  have h191 := k2Parity P 4 2 5 0 1 5 6 <|
    h.k2 4 (by decide) 2 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 4 5 (by decide)
  have rev6 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have equation := h191
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause103 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 4 5 = 1) (v6 : P.lt 4 2 5 = false) (v7 : P.sgn 4 6 = 1) : False := by
  have h193 := k2Parity P 4 3 5 2 3 5 6 <|
    h.k2 4 (by decide) 3 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 5 (by decide)
  have rev6 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have equation := h193
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause104 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 4 6 = 1) (v6 : P.lt 4 2 6 = false) : False := by
  have h194 := k2Parity P 4 3 6 2 3 6 7 <|
    h.k2 4 (by decide) 3 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := h194
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause105 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 4 7 = false) (v1 : P.sgn 4 5 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 4 5 6 = false) : False := by
  have h195 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have equation := h195
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause106 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 4 7 = true) (v1 : P.sgn 4 5 = -1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 4 5 6 = false) : False := by
  have h195 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have equation := h195
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause107 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 4 7 = true) (v1 : P.sgn 4 5 = -1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 4 5 6 = true) : False := by
  have h195 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have equation := h195
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause108 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 4 7 = true) (v1 : P.sgn 4 5 = 1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 4 5 6 = false) : False := by
  have h195 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have equation := h195
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause109 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.sgn 4 5 = -1) (v2 : P.lt 5 1 4 = false) (v3 : P.sgn 5 7 = 1) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 5 4 7 = true) : False := by
  have h196 := h.k1 5 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 5 (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have rev4 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause110 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.sgn 4 5 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 1 7 = false) : False := by
  have h196 := h.k1 5 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 5 (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause111 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.sgn 4 5 = 1) (v2 : P.lt 5 1 4 = false) (v3 : P.sgn 5 7 = -1) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 5 4 7 = false) : False := by
  have h196 := h.k1 5 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 5 (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have rev4 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause112 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 4 5 = -1) (v3 : P.lt 5 1 4 = true) : False := by
  have h197 := k2Parity P 5 2 1 0 1 1 4 <|
    h.k2 5 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have rev3 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have equation := h197
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause113 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 4 5 = 1) : False := by
  have h197 := k2Parity P 5 2 1 0 1 1 4 <|
    h.k2 5 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have equation := h197
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause114 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 4 5 = -1) (v3 : P.lt 5 1 4 = false) : False := by
  have h197 := k2Parity P 5 2 1 0 1 1 4 <|
    h.k2 5 (by decide) 2 1 0 1 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have rev3 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have equation := h197
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause115 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 1 7 = true) : False := by
  have h198 := k2Parity P 5 2 1 0 1 1 7 <|
    h.k2 5 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h198
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause116 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 5 7 = 1) : False := by
  have h198 := k2Parity P 5 2 1 0 1 1 7 <|
    h.k2 5 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have equation := h198
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause117 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = -1) : False := by
  have h198 := k2Parity P 5 2 1 0 1 1 7 <|
    h.k2 5 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have equation := h198
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause118 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 1 7 = true) : False := by
  have h198 := k2Parity P 5 2 1 0 1 1 7 <|
    h.k2 5 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h198
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause119 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 1 7 = false) : False := by
  have h198 := k2Parity P 5 2 1 0 1 1 7 <|
    h.k2 5 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h198
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause120 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 1 7 = false) : False := by
  have h198 := k2Parity P 5 2 1 0 1 1 7 <|
    h.k2 5 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h198
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause121 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 1 5 = -1) (v3 : P.sgn 4 5 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  have h199 := k2Parity P 5 2 1 0 1 4 7 <|
    h.k2 5 (by decide) 2 1 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have equation := h199
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause122 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 5 = true) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 1 3 5 = false) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 4 5 = 1) (v6 : P.lt 5 1 4 = true) : False := by
  have h201 := k2Parity P 5 2 4 0 1 3 4 <|
    h.k2 5 (by decide) 2 4 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 5 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 4 5 (by decide)
  have rev6 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have equation := h201
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause123 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 5 = true) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 1 3 5 = true) (v3 : P.lt 3 1 5 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 4 5 = 1) (v7 : P.lt 5 1 4 = true) : False := by
  have h201 := k2Parity P 5 2 4 0 1 3 4 <|
    h.k2 5 (by decide) 2 4 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 1 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 5 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.sgn_anti 4 5 (by decide)
  have rev7 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have equation := h201
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause124 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.lt 1 5 6 = true) (v2 : P.sgn 1 5 = -1) (v3 : P.sgn 5 7 = -1) : False := by
  have h202 := k2Parity P 5 2 6 0 1 6 7 <|
    h.k2 5 (by decide) 2 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have equation := h202
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause125 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.lt 1 5 6 = true) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  have h202 := k2Parity P 5 2 6 0 1 6 7 <|
    h.k2 5 (by decide) 2 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have equation := h202
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause126 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.lt 1 5 6 = false) (v2 : P.sgn 1 5 = -1) (v3 : P.sgn 5 7 = 1) (v4 : P.lt 5 1 7 = true) : False := by
  have h202 := k2Parity P 5 2 6 0 1 6 7 <|
    h.k2 5 (by decide) 2 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have rev4 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h202
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause127 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.lt 1 5 6 = false) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  have h202 := k2Parity P 5 2 6 0 1 6 7 <|
    h.k2 5 (by decide) 2 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have equation := h202
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause128 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 4 5 6 = true) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 4 5 = 1) (v4 : P.lt 5 1 4 = false) (v5 : P.sgn 5 7 = -1) : False := by
  have h205 := k2Parity P 5 1 6 1 4 6 7 <|
    h.k2 5 (by decide) 1 6 1 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have rev4 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h205
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause129 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 4 5 6 = true) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 4 5 = 1) (v4 : P.lt 5 1 4 = true) (v5 : P.sgn 5 7 = -1) : False := by
  have h205 := k2Parity P 5 1 6 1 4 6 7 <|
    h.k2 5 (by decide) 1 6 1 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have rev4 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h205
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause130 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 1 7 = false) : False := by
  have h208 := k2Parity P 5 1 6 1 7 6 7 <|
    h.k2 5 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause131 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 1 7 = false) : False := by
  have h208 := k2Parity P 5 1 6 1 7 6 7 <|
    h.k2 5 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause132 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = true) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 1 7 = true) : False := by
  have h208 := k2Parity P 5 1 6 1 7 6 7 <|
    h.k2 5 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause133 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = true) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 1 7 = false) : False := by
  have h208 := k2Parity P 5 1 6 1 7 6 7 <|
    h.k2 5 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause134 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = true) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 1 7 = true) : False := by
  have h208 := k2Parity P 5 1 6 1 7 6 7 <|
    h.k2 5 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have equation := h208
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause135 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.lt 7 2 5 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 4 5 = 1) (v4 : P.sgn 5 7 = -1) (v5 : P.lt 5 4 7 = false) (v6 : P.sgn 3 5 = -1) (v7 : P.lt 5 3 4 = true) (v8 : P.lt 5 3 7 = true) : False := by
  have h209 := k2Parity P 5 1 3 4 7 2 3 <|
    h.k2 5 (by decide) 1 3 4 7 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have rev8 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := h209
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7, ← rev8, v8] at equation

private theorem clause136 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 5 6 = false) (v1 : P.sgn 4 5 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 4 7 = false) : False := by
  have h211 := k2Parity P 5 1 6 4 7 6 7 <|
    h.k2 5 (by decide) 1 6 4 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have equation := h211
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause137 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 4 5 = -1) (v3 : P.lt 5 3 4 = false) : False := by
  have h212 := k2Parity P 5 3 4 2 3 3 4 <|
    h.k2 5 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have rev3 := P.not_lt 5 3 4 (by decide) (by decide) (by decide)
  have equation := h212
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause138 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 4 5 = 1) : False := by
  have h212 := k2Parity P 5 3 4 2 3 3 4 <|
    h.k2 5 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have equation := h212
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause139 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 4 5 = -1) : False := by
  have h212 := k2Parity P 5 3 4 2 3 3 4 <|
    h.k2 5 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have equation := h212
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause140 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 2 6 = 1) (v2 : P.lt 6 0 2 = false) : False := by
  have h215 := h.k1 6 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h215
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause141 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 6 = -1) (v1 : P.sgn 4 6 = -1) (v2 : P.lt 6 1 4 = true) : False := by
  have h216 := h.k1 6 (by decide) 1 1 7 4 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 6 (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.not_lt 6 1 4 (by decide) (by decide) (by decide)
  have equation := h216
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause142 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 1 6 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 6 0 2 = true) (v6 : P.sgn 1 6 = -1) (v7 : P.lt 6 0 1 = false) : False := by
  have h219 := k2Parity P 6 0 1 0 2 1 7 <|
    h.k2 6 (by decide) 0 1 0 2 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 1 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 1 6 (by decide)
  have rev7 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h219
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause143 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = true) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 2 4 6 = true) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 2 6 7 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.lt 6 0 2 = true) (v9 : P.sgn 4 6 = -1) (v10 : P.lt 6 0 4 = false) : False := by
  have h220 := k2Parity P 6 0 1 0 2 4 7 <|
    h.k2 6 (by decide) 0 1 0 2 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 0 6 (by decide)
  have rev7 := P.sgn_anti 2 6 (by decide)
  have rev8 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 4 6 (by decide)
  have rev10 := P.not_lt 6 0 4 (by decide) (by decide) (by decide)
  have equation := h220
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9, ← rev10, v10] at equation

private theorem clause144 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) (v7 : P.sgn 4 6 = 1) : False := by
  have h224 := k2Parity P 6 0 1 0 5 1 4 <|
    h.k2 6 (by decide) 0 1 0 5 1 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have equation := h224
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause145 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 1 6 = 1) : False := by
  have h225 := k2Parity P 6 0 1 0 5 1 7 <|
    h.k2 6 (by decide) 0 1 0 5 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.sgn_anti 1 6 (by decide)
  have equation := h225
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause146 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 6 = true) (v1 : P.lt 1 2 6 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 1 5 6 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h231 := k2Parity P 6 0 1 2 5 1 7 <|
    h.k2 6 (by decide) 0 1 2 5 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 1 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h231
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause147 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 4 5 6 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 4 6 = 1) (v6 : P.lt 6 2 4 = false) : False := by
  have h232 := k2Parity P 6 0 1 2 5 4 7 <|
    h.k2 6 (by decide) 0 1 2 5 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 4 6 (by decide)
  have rev6 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := h232
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause148 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 5 7 = -1) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 5 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause149 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 5 7 = 1) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 2 7 = -1) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause150 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 5 7 = 1) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 5 = false) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause151 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 7 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 7 0 2 = true) : False := by
  have h248 := k2Parity P 7 0 2 0 2 0 1 <|
    h.k2 7 (by decide) 0 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h248
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause152 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 3 7 = -1) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 7 2 3 = false) : False := by
  have h249 := k2Parity P 7 0 3 0 2 2 3 <|
    h.k2 7 (by decide) 0 3 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h249
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause153 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = true) (v1 : P.lt 3 0 7 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 3 7 = -1) (v6 : P.lt 7 0 3 = true) (v7 : P.lt 7 2 3 = false) : False := by
  have h249 := k2Parity P 7 0 3 0 2 2 3 <|
    h.k2 7 (by decide) 0 3 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h249
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause154 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 5 7 = -1) : False := by
  have h251 := k2Parity P 7 0 5 0 2 5 6 <|
    h.k2 7 (by decide) 0 5 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h251
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause155 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 5 7 = -1) : False := by
  have h251 := k2Parity P 7 0 5 0 2 5 6 <|
    h.k2 7 (by decide) 0 5 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h251
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause156 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 5 7 = 1) : False := by
  have h251 := k2Parity P 7 0 5 0 2 5 6 <|
    h.k2 7 (by decide) 0 5 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h251
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause157 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 0 5 = true) : False := by
  have h252 := k2Parity P 7 0 2 0 5 0 1 <|
    h.k2 7 (by decide) 0 2 0 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause158 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 0 5 = true) : False := by
  have h252 := k2Parity P 7 0 2 0 5 0 1 <|
    h.k2 7 (by decide) 0 2 0 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause159 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = true) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 0 5 = true) : False := by
  have h252 := k2Parity P 7 0 2 0 5 0 1 <|
    h.k2 7 (by decide) 0 2 0 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause160 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 0 5 = true) : False := by
  have h255 := k2Parity P 7 0 5 0 5 5 6 <|
    h.k2 7 (by decide) 0 5 0 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have equation := h255
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause161 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 0 5 = true) : False := by
  have h255 := k2Parity P 7 0 5 0 5 5 6 <|
    h.k2 7 (by decide) 0 5 0 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have equation := h255
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause162 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 0 5 = true) : False := by
  have h255 := k2Parity P 7 0 5 0 5 5 6 <|
    h.k2 7 (by decide) 0 5 0 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have equation := h255
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause163 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 7 = false) (v2 : P.lt 0 4 7 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.lt 7 0 3 = false) : False := by
  have h261 := k2Parity P 7 2 4 0 1 3 4 <|
    h.k2 7 (by decide) 2 4 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := h261
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause164 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 7 = false) (v2 : P.lt 0 4 7 = false) (v3 : P.lt 3 1 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  have h261 := k2Parity P 7 2 4 0 1 3 4 <|
    h.k2 7 (by decide) 2 4 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h261
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause165 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 3 1 7 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 3 7 = 1) : False := by
  have h261 := k2Parity P 7 2 4 0 1 3 4 <|
    h.k2 7 (by decide) 2 4 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have equation := h261
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause166 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 5 1 7 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  have h262 := k2Parity P 7 2 5 0 1 5 6 <|
    h.k2 7 (by decide) 2 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have equation := h262
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause167 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 3 7 = 1) (v3 : P.lt 7 2 3 = false) : False := by
  have h263 := k2Parity P 7 3 4 2 3 3 4 <|
    h.k2 7 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h263
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause168 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
  have h263 := k2Parity P 7 3 4 2 3 3 4 <|
    h.k2 7 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h263
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause169 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 5 7 = 1) (v7 : P.lt 7 2 5 = true) : False := by
  have h264 := k2Parity P 7 3 5 2 3 5 6 <|
    h.k2 7 (by decide) 3 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have equation := h264
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause170 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 5 7 = 1) (v5 : P.lt 7 3 5 = true) : False := by
  have h265 := k2Parity P 7 4 5 3 4 5 6 <|
    h.k2 7 (by decide) 4 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex7,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause171 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 5 = false) (v2 : P.lt 3 0 7 = true) (v3 : P.lt 4 0 6 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 3 0 6
  · exact clause37 P h hp v2 v5 v3 v8 v6 v0 v9 v7
  · exact clause36 P h v4 v1 hp v8 v9

private theorem clause172 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 5 4 7 = false) (v4 : P.lt 7 2 5 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause169 P h v0 v1 v2 hp v6 v7 v8 v4
  · exact clause170 P h v1 hp v3 v7 v8 v5

private theorem clause173 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 5 4 7 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 2 5 = true) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause74 P h v4 v1 v2 v6 v8 v9 hp
  · exact clause172 P h v0 hp v2 v3 v5 v6 v7 v9 v10

private theorem clause174 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 6 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 6 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause12 P h v4 hp v5
  · exact clause146 P h v2 v0 v3 v1 v7 v6 hp

private theorem clause175 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 6 2 4 = true) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause103 P h v0 v5 v4 hp v6 v7 v2 v8
  · exact clause104 P h v0 v5 v1 hp v6 v8 v3

private theorem clause176 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 4 2 5 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 4 5 6 = false) (v6 : P.lt 5 3 4 = false) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 4 5 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause147 P h v0 v4 v2 v5 v8 v10 hp
  · exact clause175 P h v0 v1 v3 v4 v6 hp v7 v9 v10

private theorem clause177 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 6 = true) (v1 : P.lt 2 1 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 1 2 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 2 6
  · exact clause55 P h hp v5 v6 v1 v7 v0 v2
  · exact clause52 P h v3 v4 hp v5 v7 v6 v1

private theorem clause178 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 2 1 6 = true) (v2 : P.lt 2 1 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 1 2 = -1) (v8 : P.sgn 1 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 2 6
  · exact clause174 P h hp v0 v1 v3 v4 v5 v8 v10
  · exact clause52 P h v5 v6 hp v7 v10 v9 v2

private theorem clause179 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 4 0 6 = true) (v6 : P.lt 6 0 2 = true) (v7 : P.lt 6 0 4 = false) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause3 P h hp v3 v2
  · exact clause143 P h v0 v5 v1 hp v4 v3 v8 v9 v6 v10 v7

private theorem clause180 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 4 5 6 = false) (v5 : P.lt 5 3 4 = false) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 4 5 = 1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause3 P h hp v1 v0
  · exact clause176 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause181 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 4 2 5 = false) (v5 : P.lt 4 0 6 = true) (v6 : P.lt 4 5 6 = false) (v7 : P.lt 6 0 2 = true) (v8 : P.lt 6 0 4 = false) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause179 P h v0 v1 v2 v3 hp v5 v7 v8 v9 v10 v11
  · exact clause9 P h v4 v6 hp

private theorem clause182 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 3 4 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause180 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause9 P h v2 v3 hp

private theorem clause183 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 5 1 4 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 1 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause102 P h v0 hp v2 v4 v5 v6 v1 v7
  · exact clause13 P h v3 v4 hp

private theorem clause184 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 4 2 5 = false) (v5 : P.lt 4 0 6 = true) (v6 : P.lt 4 5 6 = false) (v7 : P.lt 6 0 1 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.lt 6 1 4 = false) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 4
  · exact clause181 P h v0 v1 v2 v3 v4 v5 v6 v8 hp v10 v11 v12
  · exact clause13 P h v7 v9 hp

private theorem clause185 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 3 0 5 = true) (v2 : P.lt 5 1 3 = false) (v3 : P.lt 5 1 4 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause4 P h v0 hp v1
  · exact clause41 P h v0 v2 hp v3 v4 v5

private theorem clause186 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 3 5 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 5 = true) (v3 : P.lt 5 1 3 = true) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause4 P h v1 hp v2
  · exact clause71 P h v3 v0 v4 v6 v2 v5 hp

private theorem clause187 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 3 5 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 5 = true) (v3 : P.lt 4 0 5 = true) (v4 : P.lt 5 1 4 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 3 1 5
  · exact clause4 P h v1 hp v2
  · exact clause123 P h v2 v3 v0 hp v5 v6 v7 v4

private theorem clause188 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 5 1 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 4 5 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 1 4
  · exact clause101 P h v0 v2 hp v3 v5 v1 v6
  · exact clause141 P h v4 v6 hp

private theorem clause189 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 5 1 4 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 1 4
  · exact clause183 P h v0 v1 v2 v3 hp v4 v6 v7
  · exact clause141 P h v5 v7 hp

private theorem clause190 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 4 2 5 = false) (v5 : P.lt 4 0 6 = true) (v6 : P.lt 4 5 6 = false) (v7 : P.lt 6 0 1 = false) (v8 : P.lt 6 0 2 = true) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 6 = -1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 1 4
  · exact clause184 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v11 v12
  · exact clause141 P h v10 v12 hp

private theorem clause191 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 3 0 5 = true) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 1 4 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause122 P h v1 v2 hp v4 v5 v6 v3
  · exact clause187 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause192 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 5 = true) (v3 : P.lt 5 1 3 = true) (v4 : P.lt 5 3 4 = true) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 1 3 5
  · exact clause186 P h hp v1 v2 v3 v5 v6 v7
  · exact clause72 P h v0 v3 hp v4 v5 v7 v6 v1

private theorem clause193 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 2 1 7 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 1 2 = -1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 1 6
  · exact clause2 P h hp v2 v1
  · exact clause178 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause194 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 1 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = -1) (v8 : P.sgn 1 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 1 6
  · exact clause142 P h v0 hp v2 v6 v10 v4 v8 v3
  · exact clause177 P h hp v1 v2 v4 v5 v7 v9 v10

private theorem clause195 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 5 = true) (v3 : P.lt 3 0 7 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 3 7 = false) (v6 : P.lt 7 0 3 = true) (v7 : P.lt 7 3 5 = true) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause73 P h v0 v6 hp v5 v7 v8 v11 v2 v10 v1 v12 v3
  · exact clause42 P h v1 hp v4 v9 v10

private theorem clause196 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 5 1 4 = true) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause185 P h v1 v2 hp v4 v6 v7
  · exact clause192 P h v0 v1 v2 hp v3 v5 v7 v8

private theorem clause197 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 5 = false) (v2 : P.lt 3 0 7 = true) (v3 : P.lt 4 0 6 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause140 P h v8 v9 hp
  · exact clause171 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause198 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 4 2 5 = false) (v5 : P.lt 4 0 6 = true) (v6 : P.lt 4 5 6 = false) (v7 : P.lt 6 0 1 = false) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 6 = -1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause140 P h v8 v10 hp
  · exact clause190 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11

private theorem clause199 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 2 1 7 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 2 = -1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause140 P h v5 v9 hp
  · exact clause193 P h v0 v1 v2 v3 hp v4 v6 v7 v8 v9

private theorem clause200 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 1 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 2 = -1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause140 P h v5 v9 hp
  · exact clause194 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause201 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 4 5 6 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 6 = -1) (v9 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause144 P h v0 v3 v2 v4 v7 v8 hp v9
  · exact clause27 P h hp v5 v6 v7 v1

private theorem clause202 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 5 1 4 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 6 = -1) (v9 : P.sgn 4 5 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause189 P h v0 v2 v3 hp v5 v8 v9 v10
  · exact clause27 P h hp v4 v6 v7 v1

private theorem clause203 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 4 2 5 = false) (v5 : P.lt 4 0 6 = true) (v6 : P.lt 4 5 6 = false) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 6 = -1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause198 P h v0 v1 v2 v3 v4 v5 v6 hp v9 v10 v11 v12
  · exact clause27 P h hp v7 v8 v9 v1

private theorem clause204 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 1 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause199 P h v1 v2 v3 hp v4 v7 v8 v9 v10 v11
  · exact clause27 P h hp v5 v6 v7 v0

private theorem clause205 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 1 7 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = -1) (v8 : P.sgn 1 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause200 P h v0 v1 v2 hp v3 v6 v7 v8 v9 v10
  · exact clause27 P h hp v4 v5 v6 v0

private theorem clause206 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 1 4 = true) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 3 0 5
  · exact clause61 P h v3 v5 hp
  · exact clause191 P h v0 hp v1 v2 v4 v5 v6

private theorem clause207 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 5 1 4 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 7 0 3 = true) (v6 : P.lt 7 3 5 = true) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 3 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 0 5
  · exact clause61 P h v7 v10 hp
  · exact clause195 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause208 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 7 = true) (v3 : P.lt 4 0 6 = true) (v4 : P.lt 5 3 4 = true) (v5 : P.lt 5 1 4 = true) (v6 : P.lt 7 0 3 = false) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 3 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 0 5
  · exact clause197 P h v0 hp v2 v3 v6 v7 v8 v9 v10 v13
  · exact clause196 P h v0 v1 hp v4 v5 v9 v11 v12 v14

private theorem clause209 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause145 P h v1 v2 v6 hp
  · exact clause188 P h v0 v3 v4 v5 hp v7 v8

private theorem clause210 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 4 5 6 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause145 P h v1 v2 v7 hp
  · exact clause201 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8

private theorem clause211 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 4 5 = -1) (v10 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause145 P h v1 v2 v8 hp
  · exact clause202 P h v0 v1 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause212 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 4 2 5 = false) (v6 : P.lt 4 0 6 = true) (v7 : P.lt 4 5 6 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause145 P h v1 v2 v10 hp
  · exact clause203 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12

private theorem clause213 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause145 P h v0 v1 v7 hp
  · exact clause204 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause214 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause145 P h v0 v1 v7 hp
  · exact clause205 P h v0 v2 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause215 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 2 5 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 4 5 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause75 P h v3 v1 hp v5 v6 v7
  · exact clause135 P h v0 v4 v5 v8 v9 v2 v6 v1 hp

private theorem clause216 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = false) (v1 : P.lt 5 4 7 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause76 P h v2 v0 hp v3 v4 v5
  · exact clause11 P h v0 v1 hp

private theorem clause217 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 4 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 2 5 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause173 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause11 P h v1 v2 hp

private theorem clause218 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 0 3 = true) (v7 : P.lt 7 3 5 = true) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause207 P h v0 v1 v2 v4 hp v6 v7 v8 v9 v10 v11 v12
  · exact clause11 P h v3 v5 hp

private theorem clause220 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = false) (v1 : P.lt 5 4 7 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.lt 7 0 3 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause15 P h v3 hp v4
  · exact clause216 P h v0 v1 v2 hp v5 v6

private theorem clause222 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 2 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause16 P h v3 hp v4
  · exact clause215 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8

private theorem clause223 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 4 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 2 5 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause16 P h v3 hp v4
  · exact clause217 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8

private theorem clause224 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.lt 7 0 3 = true) (v8 : P.lt 7 2 5 = true) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 3 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause16 P h v6 hp v8
  · exact clause218 P h v0 v1 v2 v3 v4 v5 v7 hp v9 v10 v11 v12 v13

private theorem clause225 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 4 7 = true) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 4 0 6 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause30 P h v3 v4 v5 v6 v7 v1 hp v0 v2
  · exact clause38 P h v5 hp v7 v2

private theorem clause226 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause31 P h v1 v2 v3 v4 v5 hp v0
  · exact clause38 P h v3 hp v5 v0

private theorem clause227 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 3 0 7 = true) (v4 : P.lt 4 0 6 = true) (v5 : P.lt 5 3 4 = true) (v6 : P.lt 5 1 4 = true) (v7 : P.lt 7 0 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 3 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 1 3 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause208 P h v0 v2 v3 v4 v5 v6 v7 v9 v10 v11 hp v12 v13 v14 v15
  · exact clause38 P h v8 hp v10 v1

private theorem clause228 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 4 5 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause209 P h v0 v1 v2 v3 v4 v6 hp v8 v9
  · exact clause38 P h v5 hp v7 v1

private theorem clause229 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 4 5 6 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause210 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause38 P h v5 hp v6 v1

private theorem clause230 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 4 5 = -1) (v9 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause211 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9
  · exact clause38 P h v5 hp v7 v1

private theorem clause231 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 6 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 4 2 5 = false) (v6 : P.lt 4 0 6 = true) (v7 : P.lt 4 5 6 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause212 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11
  · exact clause38 P h v8 hp v9 v1

private theorem clause232 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 7 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 2 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause213 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9
  · exact clause38 P h v5 hp v6 v0

private theorem clause233 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 7 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 2 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause214 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9
  · exact clause38 P h v5 hp v6 v0

private theorem clause234 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 1 2 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 2 1 7
  · exact clause43 P h v4 v5 v0 v6 hp v1
  · exact clause151 P h hp v3 v6 v2

private theorem clause235 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 4 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 1 7
  · exact clause43 P h v8 v9 v2 v10 hp v3
  · exact clause232 P h v0 v1 hp v4 v5 v6 v7 v8 v10 v11

private theorem clause236 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 4 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 2 6 7 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 1 7
  · exact clause43 P h v8 v9 v2 v10 hp v3
  · exact clause233 P h v0 v1 hp v4 v5 v6 v7 v8 v10 v11

private theorem clause237 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 2 1 7
  · exact clause44 P h v2 v3 v0 v4 hp v1
  · exact clause45 P h v2 v3 v0 v4 hp

private theorem clause238 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 1 2 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 2 1 7
  · exact clause54 P h v0 v2 v4 v6 hp v5
  · exact clause151 P h hp v3 v6 v1

private theorem clause241 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 3 0 7 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause5 P h v0 hp v1
  · exact clause63 P h v2 v3 hp

private theorem clause242 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 0 3 7 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause163 P h v1 v2 v0 hp v4 v6 v3
  · exact clause63 P h v5 v6 hp

private theorem clause243 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 0 3 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 3 0 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause164 P h v1 v3 v0 hp v4 v7
  · exact clause81 P h v1 v5 v6 v2 v7 v3 hp

private theorem clause244 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 3 7 = true) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 3 0 7 = false) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause165 P h v1 v0 hp v5 v8
  · exact clause82 P h v1 v4 v6 v7 v2 v8 v3 hp

private theorem clause245 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 4 5 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause1 P h hp v1 v0
  · exact clause95 P h hp v4 v5 v2 v6 v3

private theorem clause246 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 4 0 6 = true) (v3 : P.lt 5 4 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 4 5 = -1) (v6 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause1 P h hp v1 v0
  · exact clause96 P h hp v0 v3 v4 v5 v6 v2

private theorem clause247 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 4 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 4 5 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause1 P h hp v1 v0
  · exact clause97 P h hp v0 v3 v4 v5 v6 v2

private theorem clause248 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 0 6 = true) (v4 : P.lt 5 4 7 = false) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause1 P h hp v1 v0
  · exact clause98 P h hp v0 v4 v5 v6 v2 v7 v3

private theorem clause249 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause1 P h hp v1 v0
  · exact clause225 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause250 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 6 = false) (v4 : P.lt 4 5 6 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause1 P h hp v1 v0
  · exact clause229 P h hp v1 v2 v3 v4 v5 v6 v7

private theorem clause252 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 4 2 5 = false) (v6 : P.lt 4 0 6 = true) (v7 : P.lt 4 5 6 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause1 P h hp v1 v0
  · exact clause231 P h hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause253 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 5 1 4 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 0 4 6
  · exact clause228 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause230 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause255 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 4 7 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause7 P h v2 v3 hp
  · exact clause246 P h v0 v1 hp v4 v5 v6 v7

private theorem clause256 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 3 0 7 = true) (v4 : P.lt 4 0 5 = true) (v5 : P.lt 5 3 4 = true) (v6 : P.lt 5 1 4 = true) (v7 : P.lt 7 0 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 3 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 1 3 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause226 P h v1 v4 hp v8 v9 v10
  · exact clause227 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause257 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 2 4 7 = true) (v4 : P.lt 2 6 7 = false) (v5 : P.lt 4 2 5 = false) (v6 : P.lt 4 0 5 = true) (v7 : P.lt 4 5 6 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause226 P h v1 v6 hp v8 v9 v10
  · exact clause252 P h v0 v1 v2 v3 v4 v5 hp v7 v8 v10 v11 v12

private theorem clause258 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause249 P h v0 v1 v2 hp v4 v5 v6
  · exact clause8 P h v2 v3 hp

private theorem clause261 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 4 5 6 = true) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 4 5 = -1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 0 6
  · exact clause250 P h v0 v1 v2 hp v4 v6 v8 v10
  · exact clause248 P h v0 v1 v3 hp v5 v7 v9 v10

private theorem clause262 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause14 P h v1 hp v2
  · exact clause60 P h hp v4 v3 v0

private theorem clause263 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 4 5 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause14 P h v3 hp v5
  · exact clause222 P h v0 v1 v2 v4 hp v6 v7 v8 v9

private theorem clause265 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 3 = true) (v9 : P.lt 7 0 5 = true) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 3 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause14 P h v6 hp v9
  · exact clause224 P h v0 v1 v2 v3 v4 v5 v7 v8 hp v10 v11 v12 v13 v14

private theorem clause266 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 4 5 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause58 P h hp v5 v4
  · exact clause222 P h v0 v1 v2 v3 hp v6 v7 v8 v9

private theorem clause268 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.lt 7 0 3 = true) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause58 P h hp v12 v11
  · exact clause224 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v13 v14

private theorem clause269 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause59 P h hp v4 v3
  · exact clause148 P h v2 v5 v1 v3 v0 hp

private theorem clause272 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 4 7 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause150 P h v6 v10 v5 v7 v3 hp
  · exact clause223 P h v0 v1 v2 v4 hp v7 v8 v9 v10

private theorem clause274 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 4 2 5 = false) (v5 : P.lt 4 0 5 = true) (v6 : P.lt 4 5 6 = false) (v7 : P.lt 7 2 3 = true) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause57 P h v7 v11 v12 hp
  · exact clause257 P h v0 v1 v2 hp v3 v4 v5 v6 v8 v9 v10 v13 v14

private theorem clause275 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 7 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause167 P h hp v2 v3 v0
  · exact clause56 P h v0 v1 v2 hp

private theorem clause279 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 1 2 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause168 P h hp v6 v7 v2
  · exact clause234 P h v0 hp v1 v3 v4 v5 v6

private theorem clause280 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 4 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause168 P h hp v10 v12 v5
  · exact clause235 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9 v10 v11

private theorem clause281 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 1 4 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause168 P h hp v10 v12 v5
  · exact clause236 P h v0 v1 v2 hp v3 v4 v6 v7 v8 v9 v10 v11

private theorem clause283 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 3 4 = false) (v5 : P.sgn 1 2 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 4 5 = 1) (v10 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause237 P h v0 hp v5 v6 v7
  · exact clause182 P h hp v1 v2 v3 v4 v6 v8 v9 v10

private theorem clause285 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 1 3 = -1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause46 P h v2 v4 hp v5
  · exact clause40 P h v1 hp v2 v3 v0

private theorem clause287 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 1 3 = -1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause53 P h v0 v2 v4 hp
  · exact clause40 P h v1 hp v2 v3 v0

private theorem clause288 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause53 P h v0 v2 v3 hp
  · exact clause48 P h v1 v2 v3 hp

private theorem clause289 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 2 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause53 P h v0 v3 v4 hp
  · exact clause85 P h hp v2 v4 v1

private theorem clause291 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause84 P h hp v2 v3 v1
  · exact clause100 P h v0 hp v2 v3

private theorem clause292 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 1 2 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause279 P h hp v1 v2 v4 v5 v6 v7 v8
  · exact clause85 P h hp v3 v6 v0

private theorem clause293 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 2 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause280 P h v0 v1 hp v2 v4 v5 v6 v8 v9 v10 v11 v12 v13
  · exact clause85 P h hp v7 v10 v3

private theorem clause294 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 4 0 2 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 2 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause281 P h v0 v1 hp v2 v4 v5 v6 v8 v9 v10 v11 v12 v13
  · exact clause85 P h hp v7 v10 v3

private theorem clause295 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 4 2 5 = false) (v4 : P.lt 4 5 6 = false) (v5 : P.lt 5 3 4 = false) (v6 : P.sgn 1 2 = 1) (v7 : P.sgn 1 3 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 4 5 = 1) (v12 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause283 P h hp v1 v3 v4 v5 v6 v8 v9 v10 v11 v12
  · exact clause40 P h v2 hp v6 v7 v0

private theorem clause301 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause28 P h v3 v2 v4 v5 v6 hp v0
  · exact clause244 P h v0 hp v1 v2 v3 v5 v6 v7 v8

private theorem clause302 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 7 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause29 P h v3 v2 v4 v5 v6 hp v1
  · exact clause0 P h v0 v1 hp

private theorem clause304 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause69 P h hp v4 v0 v3 v5 v6 v1 v7 v2
  · exact clause70 P h hp v0 v3 v5 v6 v1 v7 v2

private theorem clause306 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 7 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause152 P h hp v4 v5 v1 v6 v3 v2
  · exact clause153 P h hp v0 v4 v5 v1 v6 v3 v2

private theorem clause307 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 7 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause242 P h v1 hp v2 v3 v4 v5 v6
  · exact clause0 P h v0 v1 hp

private theorem clause308 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 3 0 7 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 7 0 3 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause242 P h v0 hp v3 v5 v6 v8 v9
  · exact clause70 P h hp v1 v4 v7 v8 v2 v9 v3

private theorem clause309 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 3 0 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause243 P h v1 hp v2 v3 v4 v5 v6 v7
  · exact clause0 P h v0 v1 hp

private theorem clause310 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 3 0 7 = false) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 1 4 = false) (v6 : P.lt 5 4 7 = false) (v7 : P.lt 7 0 2 = false) (v8 : P.lt 7 2 3 = false) (v9 : P.lt 7 0 3 = true) (v10 : P.lt 7 0 5 = true) (v11 : P.sgn 0 3 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 1 3 = 1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause265 P h hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause0 P h v0 v1 hp

private theorem clause311 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 3 0 7 = false) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 1 4 = false) (v6 : P.lt 5 4 7 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 3 = true) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 3 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 2 6 = -1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause268 P h hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause0 P h v0 v1 hp

private theorem clause314 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 0 5 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause83 P h v2 v5 v1 v3 v0 hp
  · exact clause139 P h hp v4 v5

private theorem clause316 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause92 P h v0 v1 v2 v5 v3 hp
  · exact clause138 P h hp v4 v5

private theorem clause318 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause99 P h v0 v1 v3 hp
  · exact clause138 P h hp v2 v3

private theorem clause319 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause137 P h hp v3 v4 v2
  · exact clause6 P h v0 hp v1

private theorem clause321 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = true) (v1 : P.lt 5 4 7 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause263 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause138 P h hp v5 v7

private theorem clause323 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = true) (v1 : P.lt 5 4 7 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause266 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause138 P h hp v5 v7

private theorem clause326 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 5 6 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 4 0 5 = true) (v5 : P.lt 4 5 6 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause274 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v15
  · exact clause138 P h hp v13 v14

private theorem clause337 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 3 4 = false) (v5 : P.sgn 1 2 = 1) (v6 : P.sgn 1 3 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 5 = 1) (v12 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause295 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v11 v12
  · exact clause138 P h hp v10 v11

private theorem clause343 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause301 P h v0 v1 hp v3 v4 v5 v6 v7 v8
  · exact clause26 P h v1 v2 v3 hp v5 v6

private theorem clause345 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause304 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause241 P h v1 hp v5 v6

private theorem clause346 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause306 P h hp v1 v2 v3 v4 v6 v7
  · exact clause26 P h v0 v1 v3 hp v4 v5

private theorem clause348 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 3 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause307 P h v0 v1 hp v3 v4 v5 v6
  · exact clause241 P h v2 hp v5 v6

private theorem clause349 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause308 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8
  · exact clause241 P h v2 hp v7 v8

private theorem clause350 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 3 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause309 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause26 P h v2 v3 v4 hp v5 v6

private theorem clause351 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 3 0 1 = false) (v4 : P.lt 4 0 5 = true) (v5 : P.lt 5 3 4 = true) (v6 : P.lt 5 1 4 = true) (v7 : P.lt 7 0 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 3 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 1 3 = 1) (v14 : P.sgn 2 6 = 1) (v15 : P.sgn 3 5 = -1) (v16 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause309 P h v0 v1 v3 hp v10 v11 v13 v16
  · exact clause256 P h v0 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause352 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause309 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause302 P h v0 v1 hp v3 v4 v5 v6

private theorem clause353 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 3 = true) (v9 : P.lt 7 0 5 = true) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 3 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause310 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause241 P h v2 hp v12 v14

private theorem clause355 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.lt 7 0 3 = true) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause311 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause241 P h v2 hp v10 v14

private theorem clause359 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause25 P h v1 v2 hp v4 v5
  · exact clause343 P h v0 v1 v2 hp v3 v4 v5 v6 v7

private theorem clause360 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause25 P h v1 v2 hp v4 v5
  · exact clause345 P h v0 v1 v3 hp v5 v6 v7

private theorem clause361 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause25 P h v0 v1 hp v3 v4
  · exact clause346 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause362 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause25 P h v2 v3 hp v4 v5
  · exact clause350 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause364 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 4 7 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause220 P h v3 v4 v5 hp v6 v11 v12
  · exact clause352 P h v0 v1 v2 hp v7 v8 v9 v10 v12

private theorem clause367 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 3 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause348 P h v0 v1 v2 hp v9 v12 v14
  · exact clause353 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8 v10 v11 v12 v13 v14

private theorem clause368 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause348 P h v0 v1 v2 hp v7 v10 v14
  · exact clause355 P h v0 v1 v2 v3 v4 v5 v6 hp v8 v9 v10 v11 v12 v13 v14

private theorem clause370 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 3 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause349 P h v0 v1 v2 v3 hp v4 v5 v6 v7
  · exact clause345 P h v1 v2 v3 hp v5 v6 v7

private theorem clause371 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 3 0 1 = false) (v4 : P.lt 4 0 5 = true) (v5 : P.lt 5 3 4 = true) (v6 : P.lt 5 1 4 = true) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 3 = 1) (v13 : P.sgn 2 6 = 1) (v14 : P.sgn 3 5 = -1) (v15 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause351 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause352 P h v0 v1 v3 hp v8 v9 v10 v12 v15

private theorem clause372 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 5 4 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause89 P h hp v3 v4 v0
  · exact clause10 P h hp v2 v1

private theorem clause374 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause89 P h hp v2 v6 v1
  · exact clause206 P h v0 v1 hp v3 v4 v5 v6

private theorem clause375 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 0 6 7 = false) (v3 : P.lt 3 0 1 = false) (v4 : P.lt 4 0 5 = true) (v5 : P.lt 5 3 4 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 3 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = 1) (v15 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause89 P h hp v7 v15 v4
  · exact clause371 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause376 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 5 4 7 = true) (v2 : P.sgn 1 5 = -1) (v3 : P.sgn 4 5 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause109 P h v2 v3 hp v4 v0 v1
  · exact clause10 P h hp v1 v0

private theorem clause377 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 5 4 7 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 4 5 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause111 P h v4 v5 hp v6 v1 v2
  · exact clause90 P h hp v3 v5 v0

private theorem clause380 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 5 4 7 = true) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause114 P h v0 v3 v4 hp
  · exact clause10 P h hp v2 v1

private theorem clause381 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause114 P h v0 v2 v3 hp
  · exact clause91 P h hp v1 v3 v0

private theorem clause384 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 4 5 6 = true) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 4 5 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause128 P h v0 v1 v2 v3 hp v4
  · exact clause129 P h v0 v1 v2 v3 hp v4

private theorem clause386 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause253 P h v0 v1 v2 hp v3 v4 v5 v7 v8
  · exact clause112 P h v2 v6 v7 hp

private theorem clause387 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 3 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause367 P h v0 v1 v2 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause112 P h v3 v11 v15 hp

private theorem clause389 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 4 7 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause368 P h v0 v1 v2 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause112 P h v3 v9 v15 hp

private theorem clause393 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 1 3 = -1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause39 P h v0 v2 v3 hp
  · exact clause66 P h hp v1 v3

private theorem clause396 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = -1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause64 P h hp v2 v3 v1
  · exact clause68 P h v0 hp v2 v3

private theorem clause398 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause67 P h v0 hp v2 v3 v1
  · exact clause65 P h hp v2 v3

private theorem clause399 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 1 2 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause238 P h hp v0 v1 v2 v4 v6 v7
  · exact clause65 P h hp v3 v5

private theorem clause408 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 1 3 = -1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause285 P h hp v0 v2 v3 v4 v5
  · exact clause66 P h hp v1 v3

private theorem clause410 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 1 3 = -1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause287 P h hp v0 v2 v3 v4
  · exact clause66 P h hp v1 v3

private theorem clause411 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 1 2 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause288 P h hp v0 v1 v2
  · exact clause51 P h v0 hp v1 v2

private theorem clause412 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 2 = 1) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause289 P h hp v0 v1 v3 v5
  · exact clause65 P h hp v2 v4

private theorem clause416 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 1 2 = 1) (v6 : P.sgn 1 3 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 7 = -1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 5 = 1) (v12 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause337 P h hp v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause66 P h hp v4 v6

private theorem clause418 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause360 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause65 P h hp v4 v5

private theorem clause419 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause370 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause65 P h hp v4 v5

private theorem clause420 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause154 P h hp v0 v3 v4 v1 v5
  · exact clause161 P h hp v3 v5 v2

private theorem clause421 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause155 P h hp v0 v3 v4 v1 v5
  · exact clause161 P h hp v3 v5 v2

private theorem clause422 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause156 P h hp v0 v3 v4 v1 v5
  · exact clause162 P h hp v3 v5 v2

private theorem clause423 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause160 P h hp v2 v3 v1
  · exact clause166 P h hp v0 v2 v3

private theorem clause424 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause245 P h v0 hp v1 v2 v4 v6 v7
  · exact clause161 P h hp v5 v8 v3

private theorem clause427 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 5 6 = true) (v2 : P.lt 5 4 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 4 6 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause247 P h v0 hp v1 v2 v4 v6 v7
  · exact clause161 P h hp v5 v8 v3

private theorem clause430 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 4 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause255 P h v0 hp v1 v2 v3 v5 v7 v8
  · exact clause161 P h hp v6 v9 v4

private theorem clause433 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause258 P h v0 hp v1 v2 v3 v4 v5
  · exact clause161 P h hp v5 v6 v3

private theorem clause435 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 4 7 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 4 5 = -1) (v9 : P.sgn 4 6 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause261 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause161 P h hp v7 v10 v5

private theorem clause436 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause293 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause161 P h hp v7 v13 v5

private theorem clause437 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause294 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause161 P h hp v7 v13 v5

private theorem clause438 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 1 5 6 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 4 0 5 = true) (v4 : P.lt 4 5 6 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause326 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause161 P h hp v8 v15 v6

private theorem clause446 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 4 0 5 = true) (v4 : P.lt 5 3 4 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause375 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause161 P h hp v7 v15 v5

private theorem clause448 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause386 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause161 P h hp v4 v8 v2

private theorem clause456 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 1 5 = -1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause126 P h v1 hp v2 v3 v0
  · exact clause132 P h hp v2 v3 v0

private theorem clause457 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause127 P h v1 hp v2 v3
  · exact clause134 P h hp v2 v3 v0

private theorem clause458 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = false) (v2 : P.sgn 1 5 = -1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause130 P h hp v2 v3 v0
  · exact clause124 P h v1 hp v2 v3

private theorem clause459 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = false) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause131 P h hp v2 v3 v0
  · exact clause125 P h v1 hp v2 v3

private theorem clause460 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 5 6 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 4 5 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause384 P h hp v0 v2 v3 v4
  · exact clause133 P h hp v2 v4 v1

private theorem clause461 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 5 4 7 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 4 5 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause435 P h v0 hp v1 v2 v4 v5 v6 v7 v9 v10 v11
  · exact clause133 P h hp v8 v11 v3

private theorem clause462 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 2 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause436 P h hp v0 v1 v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v14
  · exact clause133 P h hp v8 v14 v2

private theorem clause463 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 2 = -1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause437 P h hp v0 v1 v3 v4 v5 v6 v7 v9 v10 v11 v12 v13 v14
  · exact clause133 P h hp v8 v14 v2

private theorem clause464 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause438 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v10 v11 v12 v13 v14 v15 v16
  · exact clause133 P h hp v9 v16 v4

private theorem clause469 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause448 P h hp v0 v2 v3 v4 v5 v6 v7 v8
  · exact clause133 P h hp v5 v8 v1

private theorem clause477 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 1 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause19 P h v1 hp v2 v3
  · exact clause34 P h hp v3 v2 v0

private theorem clause482 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 1 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause20 P h v1 hp v2 v3
  · exact clause35 P h hp v3 v2 v0

private theorem clause493 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause32 P h hp v2 v1
  · exact clause86 P h v0 v1 v3 hp

private theorem clause500 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause32 P h hp v3 v2
  · exact clause319 P h hp v0 v1 v4 v5

private theorem clause503 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause32 P h hp v1 v0
  · exact clause412 P h hp v0 v1 v2 v3 v4

private theorem clause506 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause33 P h hp v3 v2
  · exact clause18 P h v1 hp v2 v3 v0

private theorem clause513 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 1 2 = -1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause47 P h hp v3 v4
  · exact clause35 P h hp v2 v1 v0

private theorem clause514 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause47 P h hp v2 v3
  · exact clause88 P h v0 v1 v3 hp

private theorem clause515 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 1 2 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause47 P h hp v4 v5
  · exact clause292 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause516 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause47 P h hp v2 v3
  · exact clause314 P h hp v0 v1 v3 v4 v5

private theorem clause519 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause47 P h hp v8 v9
  · exact clause462 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause520 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause47 P h hp v8 v9
  · exact clause463 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause521 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause87 P h v0 v1 v2 hp
  · exact clause291 P h v0 hp v1 v2

private theorem clause523 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 1 2 = 1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause411 P h hp v3 v4
  · exact clause35 P h hp v2 v1 v0

private theorem clause524 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause411 P h hp v2 v3
  · exact clause88 P h v0 v1 v3 hp

private theorem clause525 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause411 P h hp v2 v3
  · exact clause314 P h hp v0 v1 v3 v4 v5

private theorem clause529 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 4 5 = 1) (v5 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause105 P h hp v4 v5 v1
  · exact clause372 P h v0 v2 hp v3 v4

private theorem clause530 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 5 6 = false) (v1 : P.sgn 4 5 = -1) (v2 : P.sgn 4 6 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause136 P h v0 v1 v3 hp
  · exact clause106 P h hp v1 v2 v0

private theorem clause531 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 4 5 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause136 P h v1 v4 v5 hp
  · exact clause380 P h v0 v2 hp v3 v4

private theorem clause547 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 1 5 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 4 5 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause272 P h v0 v1 hp v3 v4 v5 v6 v8 v9 v10 v12
  · exact clause376 P h v2 hp v7 v11 v12

private theorem clause548 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 5 6 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause321 P h v1 hp v2 v3 v4 v5 v6 v7 v9
  · exact clause108 P h hp v7 v8 v0

private theorem clause549 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 4 5 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause321 P h v1 hp v3 v4 v5 v7 v8 v9 v10
  · exact clause372 P h v0 v2 hp v6 v9

private theorem clause550 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 5 6 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause323 P h v1 hp v2 v3 v4 v5 v6 v7 v9
  · exact clause108 P h hp v7 v8 v0

private theorem clause551 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 4 5 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause323 P h v1 hp v3 v5 v6 v7 v8 v9 v10
  · exact clause372 P h v0 v2 hp v4 v9

private theorem clause555 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 5 = -1) (v14 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause364 P h v0 v1 v2 v4 hp v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause107 P h hp v13 v14 v3

private theorem clause558 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 4 5 = 1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause377 P h v0 v2 hp v3 v4 v5 v7
  · exact clause108 P h hp v5 v6 v1

private theorem clause561 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 4 5 6 = true) (v5 : P.lt 5 3 4 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 1 3 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = -1) (v16 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause387 P h v0 v1 v2 v3 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause107 P h hp v15 v16 v4

private theorem clause564 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 4 0 5 = false) (v4 : P.lt 4 5 6 = true) (v5 : P.lt 5 3 4 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 7 = 1) (v12 : P.sgn 2 6 = -1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = -1) (v16 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause389 P h v0 v1 v2 v3 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause107 P h hp v15 v16 v4

private theorem clause569 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 5 6 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 4 5 = -1) (v6 : P.sgn 4 6 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause427 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause107 P h hp v5 v6 v1

private theorem clause572 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 4 5 = -1) (v9 : P.sgn 4 6 = -1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause430 P h v0 v1 v2 hp v4 v5 v6 v8 v9 v10
  · exact clause380 P h v1 v3 hp v7 v8

private theorem clause574 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 4 5 = -1) (v9 : P.sgn 4 6 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 4 7
  · exact clause461 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10
  · exact clause107 P h hp v8 v9 v2

private theorem clause575 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause262 P h hp v0 v1 v3 v4
  · exact clause420 P h hp v0 v1 v2 v3 v5

private theorem clause578 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 1 3 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause416 P h hp v0 v1 v2 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause421 P h hp v3 v4 v5 v10 v15

private theorem clause579 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 6 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause464 P h v0 hp v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
  · exact clause420 P h hp v4 v6 v8 v11 v16

private theorem clause594 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 2 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause519 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause520 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause604 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 7 = 1) (v10 : P.sgn 4 5 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause547 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause422 P h hp v2 v4 v5 v7 v11

private theorem clause607 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause503 P h v1 v2 hp v3 v4
  · exact clause49 P h v0 hp v5

private theorem clause615 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 1 3 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause50 P h v1 hp v4
  · exact clause393 P h v0 v2 hp v3

private theorem clause616 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 3 = -1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause408 P h v0 v1 hp v2 v3 v4
  · exact clause393 P h v0 v1 hp v2

private theorem clause617 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 3 = -1) (v3 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause410 P h v0 v1 hp v2 v3
  · exact clause393 P h v0 v1 hp v2

private theorem clause618 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 3 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 5 = 1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause578 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause393 P h v0 v6 hp v7

private theorem clause620 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause503 P h v2 v4 hp v5 v6
  · exact clause399 P h v0 v1 v3 v4 hp v5 v6 v7

private theorem clause631 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause523 P h v0 v1 v2 hp v3
  · exact clause513 P h v0 v1 v2 hp v3

private theorem clause633 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause524 P h v0 v1 hp v2
  · exact clause514 P h v0 v1 hp v2

private theorem clause634 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause503 P h v2 v4 hp v5 v6
  · exact clause515 P h v0 v1 v2 v3 hp v6 v7 v8

private theorem clause640 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 4 5 = -1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause525 P h v0 v1 hp v2 v3 v4
  · exact clause516 P h v0 v1 hp v2 v3 v4

private theorem clause647 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = 1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause503 P h v4 v6 hp v8 v9
  · exact clause594 P h v0 v1 v2 v3 v4 v5 v7 hp v9 v10 v11 v12 v13

private theorem clause650 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause21 P h v0 v1 v2 hp
  · exact clause398 P h hp v0 v2 v3

private theorem clause651 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause22 P h v0 v1 v2 hp
  · exact clause521 P h hp v1 v3

private theorem clause653 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 3 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause77 P h hp v1 v2 v0
  · exact clause396 P h hp v0 v1 v2

private theorem clause654 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause78 P h hp v2 v3 v0
  · exact clause506 P h hp v0 v1 v2

private theorem clause656 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause93 P h hp v1 v2 v4 v0 v3
  · exact clause633 P h hp v2 v3

private theorem clause658 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 4 5 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause94 P h hp v1 v2 v4 v0 v3
  · exact clause633 P h hp v2 v3

private theorem clause660 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 4 5 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause316 P h hp v0 v1 v2 v3 v4
  · exact clause633 P h hp v1 v2

private theorem clause661 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 3 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause362 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause398 P h hp v1 v4 v5

private theorem clause664 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 3 = 1) (v10 : P.sgn 2 6 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause446 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause398 P h hp v1 v7 v9

private theorem clause665 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause477 P h hp v0 v1 v2
  · exact clause79 P h hp v2 v3 v0

private theorem clause666 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause477 P h hp v0 v1 v2
  · exact clause80 P h hp v2 v3 v0

private theorem clause667 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause482 P h hp v0 v1 v2
  · exact clause521 P h hp v1 v3

private theorem clause670 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause493 P h hp v0 v1 v2
  · exact clause521 P h hp v0 v2

private theorem clause672 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 3 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 4 5 = -1) (v13 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause555 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause398 P h hp v1 v8 v9

private theorem clause676 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 1 3 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 4 5 = -1) (v15 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause561 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause398 P h hp v1 v9 v11

private theorem clause679 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 1 3 = 1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 4 5 = -1) (v15 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause564 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause398 P h hp v1 v7 v9

private theorem clause684 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause631 P h hp v0 v1 v2
  · exact clause633 P h hp v0 v2

private theorem clause687 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 5 6 = false) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause647 P h v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v14 v17
  · exact clause550 P h v0 v1 v4 v12 hp v13 v14 v15 v16 v17

private theorem clause688 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 3 4 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause647 P h v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v14 v16
  · exact clause551 P h v0 v1 v2 v4 v6 v12 hp v13 v14 v15 v16

private theorem clause689 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 2 3 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause579 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14 v15
  · exact clause575 P h v4 v6 v8 v11 hp v15

private theorem clause691 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 1 3 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause664 P h v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 hp v12 v13 v14 v15
  · exact clause575 P h v4 v5 v7 v11 hp v15

private theorem clause695 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 3 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 5 = 1) (v12 : P.sgn 4 6 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause269 P h v3 v4 v5 v9 hp v13
  · exact clause618 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13

private theorem clause697 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 3 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 1 3 = 1) (v14 : P.sgn 2 4 = 1) (v15 : P.sgn 2 7 = 1) (v16 : P.sgn 3 5 = 1) (v17 : P.sgn 3 7 = -1) (v18 : P.sgn 4 5 = -1) (v19 : P.sgn 4 6 = 1) (v20 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause647 P h v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 hp v17 v20
  · exact clause679 P h v0 v1 v2 v3 v4 v7 v10 v11 v12 v13 v15 hp v16 v17 v18 v19

private theorem clause698 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause654 P h v0 v2 v3 hp
  · exact clause615 P h v0 v1 v3 hp v4

private theorem clause699 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause654 P h v0 v1 v2 hp
  · exact clause616 P h v0 v2 hp v3 v4

private theorem clause700 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause654 P h v0 v1 v2 hp
  · exact clause617 P h v0 v2 hp v3

private theorem clause701 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause359 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause653 P h v1 v5 hp

private theorem clause702 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause418 P h v0 v1 v2 v3 v4 hp v5
  · exact clause653 P h v0 v4 hp

private theorem clause703 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause419 P h v0 v1 v2 v3 v4 hp v5
  · exact clause653 P h v1 v4 hp

private theorem clause704 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause607 P h v1 v2 v3 hp v4 v5
  · exact clause653 P h v0 v3 hp

private theorem clause705 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause620 P h v1 v2 v3 v4 v5 hp v6 v7
  · exact clause653 P h v0 v5 hp

private theorem clause706 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause634 P h v1 v2 v3 v4 v5 hp v6 v7 v8
  · exact clause653 P h v0 v5 hp

private theorem clause707 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause650 P h v0 v1 v2 hp
  · exact clause653 P h v0 v2 hp

private theorem clause708 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause661 P h v0 v1 v2 v3 v4 hp v5
  · exact clause653 P h v1 v4 hp

private theorem clause710 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 7 2 3 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 7 = 1) (v11 : P.sgn 4 5 = -1) (v12 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause672 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12
  · exact clause653 P h v1 v8 hp

private theorem clause714 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 2 3 = false) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 4 5 = -1) (v14 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause676 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14
  · exact clause653 P h v1 v9 hp

private theorem clause716 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause687 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16 v17
  · exact clause653 P h v0 v9 hp

private theorem clause717 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 2 7 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause688 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12 v13 v14 v15 v16
  · exact clause653 P h v0 v9 hp

private theorem clause718 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause691 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10 v11 v12 v13 v14
  · exact clause653 P h v1 v8 hp

private theorem clause719 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 3 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 2 7 = 1) (v15 : P.sgn 3 5 = 1) (v16 : P.sgn 3 7 = -1) (v17 : P.sgn 4 5 = -1) (v18 : P.sgn 4 6 = 1) (v19 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause697 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15 v16 v17 v18 v19
  · exact clause653 P h v1 v11 hp

private theorem clause720 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause666 P h v0 v1 v2 hp
  · exact clause665 P h v0 v1 v2 hp

private theorem clause721 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 5 = 1) (v12 : P.sgn 4 6 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause654 P h v0 v5 v7 hp
  · exact clause695 P h v0 v1 v2 v3 v4 v6 v7 hp v8 v9 v10 v11 v12 v13

private theorem clause727 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 4 5 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause604 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10
  · exact clause149 P h v5 v10 v4 hp

private theorem clause728 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause699 P h v0 v2 v4 v5 hp
  · exact clause149 P h v3 v6 v1 hp

private theorem clause729 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause704 P h v0 v1 v3 v5 v6 hp
  · exact clause149 P h v4 v7 v2 hp

private theorem clause730 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause705 P h v0 v1 v2 v4 v5 v6 v7 hp
  · exact clause149 P h v5 v8 v3 hp

private theorem clause731 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause706 P h v0 v1 v2 v4 v5 v6 v7 hp v8
  · exact clause149 P h v5 v9 v3 hp

private theorem clause732 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause704 P h v0 v1 v3 v4 v5 hp
  · exact clause275 P h v2 v5 hp v6

private theorem clause733 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause716 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14 v15 v16
  · exact clause361 P h v0 v4 v5 v8 v9 hp v13

private theorem clause734 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause717 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12 v13 v14 v15
  · exact clause361 P h v0 v4 v5 v8 v9 hp v13

private theorem clause735 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.lt 7 0 5 = true) (v9 : P.sgn 0 4 = 1) (v10 : P.sgn 0 7 = -1) (v11 : P.sgn 0 3 = -1) (v12 : P.sgn 1 5 = 1) (v13 : P.sgn 2 4 = 1) (v14 : P.sgn 3 5 = 1) (v15 : P.sgn 3 7 = -1) (v16 : P.sgn 4 5 = -1) (v17 : P.sgn 4 6 = 1) (v18 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause719 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14 v15 v16 v17 v18
  · exact clause361 P h v1 v6 v7 v10 v11 hp v15

private theorem clause736 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 2 3 = true) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause704 P h v1 v5 v8 v10 v12 hp
  · exact clause689 P h v0 v2 v3 v4 v5 v6 v7 v8 v9 v11 v12 hp v13 v14 v15 v16

private theorem clause739 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = 1) (v4 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause699 P h v0 v2 v3 v4 hp
  · exact clause698 P h v0 v1 v2 v3 hp

private theorem clause740 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = 1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause704 P h v1 v4 v6 v8 v10 hp
  · exact clause718 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v11 v12 v13 v14

private theorem clause741 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 4 5 = 1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause699 P h v0 v5 v7 v8 hp
  · exact clause721 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12

private theorem clause744 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 3 4 = true) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = 1) (v16 : P.sgn 4 6 = -1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause548 P h v3 v4 v6 hp v7 v13 v14 v15 v16 v17
  · exact clause736 P h v0 v1 v2 v3 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v15 v16 v17

private theorem clause745 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 4 5 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause549 P h v2 v3 v4 v5 hp v6 v7 v10 v11 v12 v13
  · exact clause703 P h v0 v1 hp v8 v9 v11

private theorem clause747 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 4 5 = -1) (v13 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause714 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause703 P h v0 v1 hp v7 v8 v11

private theorem clause751 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 1 5 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 4 5 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause727 P h v1 v2 v3 hp v4 v6 v8 v10 v11 v12 v13
  · exact clause730 P h v0 v3 hp v4 v5 v6 v7 v9 v13

private theorem clause752 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 3 7 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause731 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause730 P h v0 v1 hp v2 v3 v4 v5 v6 v8

private theorem clause754 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 3 7 = 1) (v12 : P.sgn 4 5 = -1) (v13 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause732 P h v1 v4 hp v6 v8 v9 v11
  · exact clause710 P h v0 v1 v2 v3 hp v5 v6 v7 v8 v10 v11 v12 v13

private theorem clause757 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 3 7 = 1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause732 P h v1 v5 hp v7 v9 v11 v13
  · exact clause736 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v14 v15 v16

private theorem clause758 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause733 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause702 P h v0 v4 hp v7 v8 v12

private theorem clause759 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause734 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause702 P h v0 v4 hp v7 v8 v12

private theorem clause760 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 4 5 = -1) (v16 : P.sgn 4 6 = 1) (v17 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause735 P h v0 v1 v2 v3 v4 v5 v6 hp v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
  · exact clause702 P h v1 v6 hp v9 v10 v14

private theorem clause762 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 3 4 = true) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 2 = false) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 3 5 = -1) (v14 : P.sgn 4 5 = 1) (v15 : P.sgn 4 6 = -1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause757 P h v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14 v15 v16
  · exact clause744 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14 v15 v16

private theorem clause763 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause740 P h v0 v1 v2 v3 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14
  · exact clause745 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v12 hp v13 v14

private theorem clause765 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 4 5 = -1) (v14 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause754 P h v0 v1 v3 v4 v5 v6 v7 v8 v9 v11 v12 hp v13 v14
  · exact clause747 P h v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v12 hp v13 v14

private theorem clause768 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 1 5 = -1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 5 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause751 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v11 v12
  · exact clause752 P h v0 v3 v4 v5 v6 v7 v9 hp v12

private theorem clause769 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause701 P h v0 v1 v5 v7 v8 v9 hp
  · exact clause758 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14 v15

private theorem clause772 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause708 P h v0 v1 v5 v8 v9 hp
  · exact clause759 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13 v14

private theorem clause773 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 4 = 1) (v9 : P.sgn 0 7 = -1) (v10 : P.sgn 0 3 = -1) (v11 : P.sgn 1 5 = 1) (v12 : P.sgn 2 4 = 1) (v13 : P.sgn 3 5 = 1) (v14 : P.sgn 4 5 = -1) (v15 : P.sgn 4 6 = 1) (v16 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause708 P h v0 v1 v6 v9 v10 hp
  · exact clause760 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 hp v14 v15 v16

private theorem clause776 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 4 5 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause729 P h v0 hp v3 v4 v5 v6 v8 v11
  · exact clause768 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause777 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 4 5 = 1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause739 P h v0 hp v4 v6 v7
  · exact clause741 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause780 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 4 5 6 = false) (v4 : P.lt 5 3 4 = true) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = -1) (v13 : P.sgn 4 5 = 1) (v14 : P.sgn 4 6 = -1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause762 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  · exact clause769 P h v0 v1 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause781 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = true) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 5 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause763 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause772 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause782 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 0 4 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 4 0 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.lt 5 3 4 = false) (v5 : P.lt 5 1 7 = false) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 4 = 1) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = -1) (v10 : P.sgn 1 5 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 5 = 1) (v13 : P.sgn 4 5 = -1) (v14 : P.sgn 4 6 = 1) (v15 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause765 P h v0 v1 v2 v3 v4 hp v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause773 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11 v12 v13 v14 v15

private theorem clause783 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 4 5 6 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 4 5 = -1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause17 P h v3 v4 hp
  · exact clause424 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause784 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause17 P h v3 v4 hp
  · exact clause433 P h hp v0 v1 v2 v3 v4 v5

private theorem clause785 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 5 6 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 4 5 = -1) (v5 : P.sgn 4 6 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause17 P h v2 v3 hp
  · exact clause569 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause786 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 4 5 6 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause17 P h v4 v5 hp
  · exact clause572 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause787 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 5 = 1) (v13 : P.sgn 4 6 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause781 P h hp v0 v1 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14
  · exact clause780 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14

private theorem clause788 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 4 5 = -1) (v13 : P.sgn 4 6 = 1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause782 P h hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause574 P h hp v1 v2 v4 v5 v6 v7 v9 v12 v13 v14

private theorem clause789 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause530 P h v1 v7 hp v8
  · exact clause469 P h v0 v2 v3 v4 v5 v6 v7 hp v8

private theorem clause790 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 5 = 1) (v12 : P.sgn 4 5 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause788 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13
  · exact clause469 P h v1 v4 v5 v6 v7 v9 v12 hp v13

private theorem clause791 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 5 3 4 = false) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = 1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 5 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause777 P h v0 v2 v3 v5 v6 v7 v8 v10 v11 v12 hp v13
  · exact clause558 P h v1 v2 v4 v6 v9 v12 hp v13

private theorem clause792 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 4 5 6 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 4 5 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause785 P h v1 v2 v3 v4 v5 hp v6
  · exact clause783 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause793 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 4 5 6 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause785 P h v1 v3 v4 v5 v7 hp v8
  · exact clause786 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8

private theorem clause794 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 5 3 4 = true) (v4 : P.lt 5 1 7 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 4 = 1) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = -1) (v9 : P.sgn 1 5 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 5 = -1) (v12 : P.sgn 4 5 = 1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause529 P h v1 v2 v4 v6 v12 hp
  · exact clause787 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp v13

private theorem clause795 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 4 5 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 5 6
  · exact clause531 P h v0 hp v1 v5 v6 v7
  · exact clause793 P h v0 hp v1 v2 v3 v4 v5 v6 v7

private theorem clause796 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 4 5 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 5 6
  · exact clause784 P h v0 hp v1 v2 v3 v5
  · exact clause792 P h v0 hp v1 v2 v3 v4 v5

private theorem clause797 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 5 = 1) (v11 : P.sgn 4 5 = -1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 5 6
  · exact clause789 P h v1 hp v3 v4 v5 v6 v8 v11 v12
  · exact clause790 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause798 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 5 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 5 6
  · exact clause791 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause460 P h hp v3 v8 v11 v12

private theorem clause799 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = -1) (v8 : P.sgn 1 5 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 5 = -1) (v11 : P.sgn 4 5 = 1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 5 6
  · exact clause794 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  · exact clause460 P h hp v3 v8 v11 v12

private theorem clause800 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause728 P h v0 v2 v3 hp v4 v5 v6
  · exact clause157 P h v1 hp v6 v2

private theorem clause801 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 3 4 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 4 5 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause776 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10
  · exact clause157 P h v2 hp v10 v3

private theorem clause802 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause423 P h v0 v1 hp v2
  · exact clause159 P h v0 hp v2 v1

private theorem clause803 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 4 5 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause158 P h v1 hp v6 v2
  · exact clause795 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause804 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 4 0 5 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 4 5 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause158 P h v1 hp v5 v2
  · exact clause796 P h v0 v2 v3 hp v4 v5

private theorem clause805 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 4 5 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause158 P h v3 hp v11 v4
  · exact clause797 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11

private theorem clause806 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 4 5 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause158 P h v3 hp v11 v4
  · exact clause798 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11

private theorem clause807 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 4 5 = 1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause158 P h v3 hp v11 v4
  · exact clause799 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9 v10 v11

private theorem clause808 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 3 4 = true) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 4 5 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause62 P h v1 hp
  · exact clause318 P h v0 v2 hp v3

private theorem clause810 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 4 5 = -1) (v10 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause805 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10
  · exact clause500 P h v1 v2 v5 v6 hp v9

private theorem clause813 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 4 5 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause374 P h v0 v1 v3 v4 v5 hp v7
  · exact clause660 P h v2 v3 v6 hp v7

private theorem clause814 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 5 = -1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 4 5 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause640 P h v1 v5 v8 hp v9
  · exact clause801 P h v0 v2 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause815 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 4 5 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause62 P h v6 hp
  · exact clause806 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause816 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 3 4 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 1 5 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 4 5 = 1) (v10 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause374 P h v0 v1 v5 v6 v7 hp v9
  · exact clause807 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10

private theorem clause817 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = false) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 4 5 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 4
  · exact clause810 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause656 P h v1 hp v4 v7 v8

private theorem clause818 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 4 5 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 4
  · exact clause813 P h v0 v1 hp v4 v5 v6 v7 v8
  · exact clause816 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause819 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 4 5 = -1) (v9 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 3 4
  · exact clause814 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause658 P h v1 hp v4 v7 v8

private theorem clause820 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 5 = true) (v2 : P.lt 5 1 7 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 3 = 1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 4 5 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 3 4
  · exact clause815 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause808 P h hp v5 v7 v8

private theorem clause821 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 5
  · exact clause113 P h hp v5 v7
  · exact clause818 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause822 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 5
  · exact clause113 P h hp v5 v7
  · exact clause820 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause823 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 0 5
  · exact clause121 P h hp v2 v5 v7 v8
  · exact clause819 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause824 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 4 5 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 5
  · exact clause804 P h hp v0 v1 v2 v4 v5
  · exact clause803 P h hp v0 v1 v2 v3 v4 v5

private theorem clause825 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 4 5 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 5
  · exact clause817 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  · exact clause381 P h hp v3 v5 v7

private theorem clause826 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 5 (by decide) with hp | hp
  · exact clause110 P h v5 hp v7 v1
  · exact clause823 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause827 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 5 (by decide) with hp | hp
  · exact clause822 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause824 P h v1 v2 v3 v5 hp v7

private theorem clause828 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 5 (by decide) with hp | hp
  · exact clause821 P h v0 v1 v2 v3 v4 v5 v6 hp v7
  · exact clause825 P h v0 v1 v2 v3 v4 v5 v6 hp v7

private theorem clause829 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause684 P h v1 v2 hp
  · exact clause651 P h v0 v1 v2 hp

private theorem clause830 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause684 P h v1 v2 hp
  · exact clause667 P h v0 v1 v2 hp

private theorem clause831 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause826 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause670 P h v3 v4 hp

private theorem clause832 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause828 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause670 P h v3 v4 hp

private theorem clause833 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause700 P h v0 v3 v4 hp
  · exact clause800 P h v0 v1 v2 v3 v4 hp v5

private theorem clause834 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 5 1 7 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause700 P h v0 v3 v4 hp
  · exact clause827 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause835 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause707 P h hp v0 v1
  · exact clause720 P h hp v0 v1

private theorem clause836 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 0 3 = 1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause829 P h hp v0 v1
  · exact clause830 P h hp v0 v1

private theorem clause837 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause831 P h hp v0 v1 v2 v3 v4 v5
  · exact clause24 P h hp v2 v3

private theorem clause838 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause832 P h hp v0 v1 v2 v3 v4 v5
  · exact clause24 P h hp v2 v3

private theorem clause839 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = 1) (v4 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause833 P h hp v0 v1 v2 v3 v4
  · exact clause23 P h hp v2 v3

private theorem clause840 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = 1) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause834 P h hp v0 v1 v2 v3 v4 v5
  · exact clause23 P h hp v2 v3

private theorem clause841 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 5 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause837 P h v0 v1 hp v2 v3 v4
  · exact clause835 P h hp v2

private theorem clause842 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause838 P h v0 v1 hp v2 v3 v4
  · exact clause835 P h hp v2

private theorem clause843 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause836 P h hp v2
  · exact clause839 P h v0 v1 hp v2 v3

private theorem clause844 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause836 P h hp v2
  · exact clause840 P h v0 v1 hp v2 v3 v4

private theorem clause845 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 1 5 = -1) (v3 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 0 3 (by decide) with hp | hp
  · exact clause843 P h v0 v1 hp v3
  · exact clause841 P h v0 v1 hp v2 v3

private theorem clause846 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 3 (by decide) with hp | hp
  · exact clause844 P h v0 v1 hp v2 v3
  · exact clause842 P h v0 v1 hp v2 v3

private theorem clause847 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause119 P h v0 v1 v2 hp
  · exact clause802 P h hp v0 v2

private theorem clause848 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause120 P h v0 v1 v2 hp
  · exact clause457 P h hp v0 v1 v2

private theorem clause849 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause458 P h hp v0 v1 v2
  · exact clause115 P h v0 v1 v2 hp

private theorem clause850 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause459 P h hp v0 v1 v2
  · exact clause118 P h v0 v1 v2 hp

private theorem clause851 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 1 5 = -1) (v2 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause845 P h hp v0 v1 v2
  · exact clause456 P h hp v0 v1 v2

private theorem clause852 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause846 P h hp v0 v1 v2
  · exact clause802 P h hp v0 v2

private theorem clause853 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 0 5
  · exact clause116 P h hp v0 v1
  · exact clause851 P h hp v0 v1

private theorem clause854 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 0 5
  · exact clause117 P h hp v0 v1
  · exact clause852 P h hp v0 v1

private theorem clause855 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 0 5
  · exact clause849 P h hp v0 v1
  · exact clause847 P h hp v0 v1

private theorem clause856 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 0 5
  · exact clause850 P h hp v0 v1
  · exact clause848 P h hp v0 v1

private theorem clause857 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause856 P h hp v0
  · exact clause853 P h hp v0

private theorem clause858 (P : Pattern sevenVertex7) (h : Satisfies P) (v0 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause854 P h hp v0
  · exact clause855 P h hp v0

private theorem clause859 (P : Pattern sevenVertex7) (h : Satisfies P)  : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause857 P h hp
  · exact clause858 P h hp

theorem seven_vertex_case_7 (P : Pattern sevenVertex7) : ¬ Satisfies P := by
  intro h
  exact clause859 P h
theorem seven_vertex_entry_7 : (instances 7)[7]? =
    some ("theta_2_3_3_rot1", sevenVertex7) := rfl

end Thrackle

#print axioms Thrackle.seven_vertex_case_7
#print axioms Thrackle.seven_vertex_entry_7
