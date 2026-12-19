import SevenVertexSupport
namespace Thrackle
def sevenVertex5 : Inst := ⟨7, #[(0, 1), (0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 6), (6, 1)], [(0, [0, 1, 3]), (1, [0, 7, 2])]⟩
open SevenVertexSupport

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 2 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 2 7 = false) : False := by
  have rev0 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 2 5 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 3 2 7 = false) : False := by
  have rev0 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 2 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 3 5 7 = false) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 5 6 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 6 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 5 0 7 = false) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 0 3 7 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 5 0 7 = true) : False := by
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 7 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause8 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause9 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause10 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 0 3 = false) : False := by
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 0 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause11 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.lt 7 3 5 = false) : False := by
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 4 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause12 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.lt 7 3 5 = true) : False := by
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 5 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause13 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  have h94 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h94
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause14 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = -1) : False := by
  have h94 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h94
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause15 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  have h94 := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h94
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause16 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  have h95 := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause17 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) : False := by
  have h96 := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause18 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = -1) : False := by
  have h97 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have equation := h97
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause19 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) : False := by
  have h98 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := h98
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause20 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) : False := by
  have h98 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have equation := h98
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause21 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 5 6 = false) : False := by
  have h103 := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have equation := h103
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause22 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 1 7 = -1) : False := by
  have h104 := h.k1 1 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 7 (by decide)
  have equation := h104
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0] at equation

private theorem clause23 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 1 7 = 1) : False := by
  have h108 := k2Parity P 1 1 6 0 2 6 7 <|
    h.k2 1 (by decide) 1 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause24 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 2 3 = 1) : False := by
  have h123 := h.k1 2 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 3 (by decide)
  have equation := h123
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0] at equation

private theorem clause25 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  have h124 := k2Parity P 2 0 3 0 1 3 4 <|
    h.k2 2 (by decide) 0 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h124
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause26 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  have h124 := k2Parity P 2 0 3 0 1 3 4 <|
    h.k2 2 (by decide) 0 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h124
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause27 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h125 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h125
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause28 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h126 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h126
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause29 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.sgn 2 6 = 1) : False := by
  have h127 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have equation := h127
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause30 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 2 3 4 = true) : False := by
  have h128 := k2Parity P 2 0 3 0 3 3 4 <|
    h.k2 2 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have equation := h128
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause31 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have h128 := k2Parity P 2 0 3 0 3 3 4 <|
    h.k2 2 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h128
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause32 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have h132 := k2Parity P 2 0 3 1 3 3 4 <|
    h.k2 2 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h132
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause33 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 2 3 = -1) (v1 : P.sgn 3 7 = -1) : False := by
  have h142 := h.k1 3 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 3 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have equation := h142
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1] at equation

private theorem clause34 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 2 3 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 3 2 7 = true) : False := by
  have h142 := h.k1 3 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 3 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := h142
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause35 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 5 = 1) : False := by
  have h144 := k2Parity P 3 1 4 0 2 4 5 <|
    h.k2 3 (by decide) 1 4 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause36 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.lt 3 2 5 = false) : False := by
  have h144 := k2Parity P 3 1 4 0 2 4 5 <|
    h.k2 3 (by decide) 1 4 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause37 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.lt 3 2 5 = false) : False := by
  have h144 := k2Parity P 3 1 4 0 2 4 5 <|
    h.k2 3 (by decide) 1 4 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause38 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 2 3 6 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  have h145 := k2Parity P 3 1 5 0 2 5 6 <|
    h.k2 3 (by decide) 1 5 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 3 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have equation := h145
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7] at equation

private theorem clause39 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 1 3 = false) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 2 3 = -1) : False := by
  have h147 := k2Parity P 3 1 2 0 7 1 2 <|
    h.k2 3 (by decide) 1 2 0 7 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause40 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause41 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause42 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause43 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.lt 3 5 7 = true) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause44 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.lt 3 5 7 = true) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause45 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.lt 3 5 7 = false) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause46 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause47 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.lt 3 5 7 = false) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause48 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause49 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.lt 3 5 7 = true) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause50 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) : False := by
  have h148 := k2Parity P 3 1 4 0 7 4 5 <|
    h.k2 3 (by decide) 1 4 0 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h148
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause51 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.lt 3 5 7 = false) (v6 : P.sgn 3 6 = 1) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause52 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause53 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = true) (v7 : P.sgn 3 6 = 1) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause54 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 3 6 7 = true) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause55 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.lt 3 5 7 = false) (v6 : P.sgn 3 6 = -1) (v7 : P.lt 3 6 7 = true) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause56 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.lt 3 5 7 = true) (v6 : P.sgn 3 6 = -1) (v7 : P.lt 3 6 7 = false) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause57 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.lt 3 6 7 = true) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause58 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = false) (v7 : P.sgn 3 6 = -1) (v8 : P.lt 3 6 7 = true) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause59 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = true) (v7 : P.sgn 3 6 = -1) (v8 : P.lt 3 6 7 = false) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause60 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = false) (v7 : P.sgn 3 6 = -1) (v8 : P.lt 3 6 7 = false) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause61 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = true) (v7 : P.sgn 3 6 = -1) (v8 : P.lt 3 6 7 = true) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause62 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.lt 3 5 7 = true) (v6 : P.sgn 3 6 = 1) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause63 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = true) (v7 : P.sgn 3 6 = 1) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause64 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.lt 3 5 7 = false) (v6 : P.sgn 3 6 = -1) (v7 : P.lt 3 6 7 = false) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause65 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.lt 3 5 7 = true) (v6 : P.sgn 3 6 = -1) (v7 : P.lt 3 6 7 = true) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause66 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = false) (v7 : P.sgn 3 6 = -1) (v8 : P.lt 3 6 7 = false) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause67 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.lt 3 5 7 = true) (v7 : P.sgn 3 6 = -1) (v8 : P.lt 3 6 7 = true) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause68 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.lt 3 6 7 = true) : False := by
  have h149 := k2Parity P 3 1 5 0 7 5 6 <|
    h.k2 3 (by decide) 1 5 0 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h149
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause69 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  have h150 := k2Parity P 3 1 6 0 7 6 7 <|
    h.k2 3 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h150
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause70 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 6 7 = false) : False := by
  have h150 := k2Parity P 3 1 6 0 7 6 7 <|
    h.k2 3 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h150
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause71 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 3 = true) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 6 7 = true) : False := by
  have h150 := k2Parity P 3 1 6 0 7 6 7 <|
    h.k2 3 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h150
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause72 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 3 7 = 1) (v4 : P.lt 3 2 7 = false) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 3 2 6 = false) (v7 : P.lt 3 6 7 = true) : False := by
  have h154 := k2Parity P 3 1 6 2 7 6 7 <|
    h.k2 3 (by decide) 1 6 2 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h154
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause73 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 1 3 = false) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.lt 3 2 5 = false) : False := by
  have h155 := k2Parity P 3 2 4 1 2 4 5 <|
    h.k2 3 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have equation := h155
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause74 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 1 3 = false) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  have h155 := k2Parity P 3 2 4 1 2 4 5 <|
    h.k2 3 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h155
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause75 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 1 3 = true) (v1 : P.lt 2 3 4 = false) (v2 : P.lt 2 3 5 = true) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 5 = -1) : False := by
  have h155 := k2Parity P 3 2 4 1 2 4 5 <|
    h.k2 3 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 3 (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have equation := h155
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause76 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 1 3 = true) (v1 : P.lt 2 3 4 = true) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 5 = -1) : False := by
  have h155 := k2Parity P 3 2 4 1 2 4 5 <|
    h.k2 3 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 3 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have equation := h155
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause77 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 1 3 = false) (v1 : P.lt 6 1 3 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 5 2 3 = true) (v4 : P.lt 2 3 6 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.lt 3 2 5 = false) (v9 : P.sgn 3 6 = 1) (v10 : P.lt 3 2 6 = false) : False := by
  have h156 := k2Parity P 3 2 5 1 2 5 6 <|
    h.k2 3 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 3 (by decide)
  have rev7 := P.sgn_anti 3 5 (by decide)
  have rev8 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 3 6 (by decide)
  have rev10 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have equation := h156
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9, ← rev10, v10] at equation

private theorem clause78 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 1 3 = false) (v1 : P.lt 6 1 3 = false) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 2 3 6 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.lt 3 2 5 = false) (v8 : P.sgn 3 6 = 1) (v9 : P.lt 3 2 6 = false) : False := by
  have h156 := k2Parity P 3 2 5 1 2 5 6 <|
    h.k2 3 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 3 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have rev8 := P.sgn_anti 3 6 (by decide)
  have rev9 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have equation := h156
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, ← rev7, v7, rev8, v8, ← rev9, v9] at equation

private theorem clause79 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 1 3 = true) (v1 : P.lt 6 1 3 = false) (v2 : P.lt 2 3 5 = false) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 2 3 6 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 5 = -1) (v8 : P.lt 3 2 5 = false) (v9 : P.sgn 3 6 = 1) (v10 : P.lt 3 2 6 = false) : False := by
  have h156 := k2Parity P 3 2 5 1 2 5 6 <|
    h.k2 3 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 3 (by decide)
  have rev7 := P.sgn_anti 3 5 (by decide)
  have rev8 := P.not_lt 3 2 5 (by decide) (by decide) (by decide)
  have rev9 := P.sgn_anti 3 6 (by decide)
  have rev10 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have equation := h156
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, ← rev5, v5, rev6, v6, rev7, v7, ← rev8, v8, rev9, v9, ← rev10, v10] at equation

private theorem clause80 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 1 3 = true) (v1 : P.lt 6 1 3 = false) (v2 : P.lt 2 3 5 = true) (v3 : P.lt 2 3 6 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.lt 3 2 6 = false) : False := by
  have h156 := k2Parity P 3 2 5 1 2 5 6 <|
    h.k2 3 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 5 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 3 (by decide)
  have rev6 := P.sgn_anti 3 5 (by decide)
  have rev7 := P.sgn_anti 3 6 (by decide)
  have rev8 := P.not_lt 3 2 6 (by decide) (by decide) (by decide)
  have equation := h156
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, ← rev4, v4, rev5, v5, rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause81 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 1 3 = true) (v1 : P.lt 7 1 3 = true) (v2 : P.lt 2 3 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 3 2 7 = false) : False := by
  have h157 := k2Parity P 3 2 6 1 2 6 7 <|
    h.k2 3 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 1 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 3 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 3 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have rev7 := P.not_lt 3 2 7 (by decide) (by decide) (by decide)
  have equation := h157
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause82 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = false) : False := by
  have h158 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause83 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  have h158 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause84 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = true) : False := by
  have h158 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have equation := h158
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause85 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause86 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause87 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause88 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause89 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 3 5 6 = false) (v7 : P.sgn 3 7 = 1) (v8 : P.lt 3 5 7 = false) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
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
  have rev8 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause90 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 3 5 6 = true) (v7 : P.sgn 3 7 = 1) (v8 : P.lt 3 5 7 = true) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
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
  have rev8 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause91 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 3 5 6 = true) (v7 : P.sgn 3 7 = 1) (v8 : P.lt 3 5 7 = false) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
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
  have rev8 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause92 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 3 5 6 = true) (v7 : P.sgn 3 7 = 1) (v8 : P.lt 3 5 7 = false) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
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
  have rev8 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause93 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 3 7 = 1) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 5 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.sgn_anti 3 7 (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6] at equation

private theorem clause94 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 3 5 6 = false) (v7 : P.sgn 3 7 = 1) (v8 : P.lt 3 5 7 = false) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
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
  have rev8 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause95 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.lt 3 5 6 = true) (v7 : P.sgn 3 7 = 1) (v8 : P.lt 3 5 7 = true) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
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
  have rev8 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause96 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 3 7 = 1) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
    h.k2 3 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 3 6 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause97 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.lt 3 5 6 = false) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 3 5 7 = false) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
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
  have rev7 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause98 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.lt 3 5 6 = true) (v6 : P.sgn 3 7 = 1) (v7 : P.lt 3 5 7 = true) : False := by
  have h159 := k2Parity P 3 4 6 4 5 6 7 <|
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
  have rev7 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h159
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause99 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 5 7 = true) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause100 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 5 7 = false) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause101 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 5 7 = false) (v6 : P.lt 3 6 7 = true) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause102 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 3 5 6 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 3 6 7 = true) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause103 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.lt 3 5 6 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 5 7 = false) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause104 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.lt 3 5 6 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 5 7 = true) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause105 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) (v4 : P.lt 3 5 6 = false) (v5 : P.sgn 3 7 = 1) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause106 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) (v4 : P.lt 3 5 6 = true) (v5 : P.sgn 3 7 = 1) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause107 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) (v4 : P.lt 3 5 6 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 5 7 = true) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause108 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 3 5 6 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 5 7 = false) (v7 : P.lt 3 6 7 = true) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause109 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.lt 3 5 6 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.lt 3 6 7 = true) : False := by
  have h160 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.sgn_anti 3 6 (by decide)
  have rev4 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have equation := h160
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause110 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 1 4 = 1) : False := by
  have h161 := h.k1 4 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have equation := h161
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1] at equation

private theorem clause111 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 0 2 = false) (v3 : P.sgn 4 7 = 1) : False := by
  have h162 := h.k1 4 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have equation := h162
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause112 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = -1) : False := by
  have h169 := k2Parity P 4 0 1 0 3 0 2 <|
    h.k2 4 (by decide) 0 1 0 3 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h169
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause113 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.lt 4 0 2 = false) : False := by
  have h169 := k2Parity P 4 0 1 0 3 0 2 <|
    h.k2 4 (by decide) 0 1 0 3 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h169
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause114 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 4 7 = 1) : False := by
  have h170 := k2Parity P 4 0 1 0 3 0 7 <|
    h.k2 4 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := h170
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause115 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 4 7 = -1) : False := by
  have h170 := k2Parity P 4 0 1 0 3 0 7 <|
    h.k2 4 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := h170
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause116 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 4 = -1) (v4 : P.lt 4 0 2 = true) : False := by
  have h172 := k2Parity P 4 0 2 0 3 1 2 <|
    h.k2 4 (by decide) 0 2 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 1 4 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := h172
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause117 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 4 6 7 = false) : False := by
  have h192 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have equation := h192
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause118 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = 1) : False := by
  have h192 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := h192
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause119 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = -1) : False := by
  have h192 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have equation := h192
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause120 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 1 5 = -1) (v4 : P.lt 5 0 1 = true) : False := by
  have h193 := h.k1 5 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 5 (by decide)
  have rev4 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have equation := h193
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause121 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 5 0 3 = false) (v3 : P.sgn 1 5 = 1) : False := by
  have h193 := h.k1 5 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 5 (by decide)
  have equation := h193
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause122 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 0 7 = true) : False := by
  have h194 := h.k1 5 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := h194
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause123 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 2 5 = 1) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 5 7 = -1) (v4 : P.lt 5 0 7 = true) : False := by
  have h194 := h.k1 5 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 5 (by decide)
  have rev1 := P.sgn_anti 2 5 (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 5 7 (by decide)
  have rev4 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := h194
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause124 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 3 5 = -1) (v4 : P.lt 5 0 3 = false) (v5 : P.sgn 5 7 = -1) (v6 : P.lt 5 3 7 = true) : False := by
  have h202 := k2Parity P 5 0 1 0 3 0 7 <|
    h.k2 5 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := h202
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause125 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 3 5 = 1) (v4 : P.lt 5 0 3 = false) (v5 : P.sgn 5 7 = 1) (v6 : P.lt 5 0 7 = false) (v7 : P.lt 5 3 7 = false) : False := by
  have h202 := k2Parity P 5 0 1 0 3 0 7 <|
    h.k2 5 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 5 (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev7 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := h202
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6, ← rev7, v7] at equation

private theorem clause126 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 0 3 = false) (v4 : P.sgn 5 7 = -1) (v5 : P.lt 5 3 7 = false) : False := by
  have h202 := k2Parity P 5 0 1 0 3 0 7 <|
    h.k2 5 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 3 5 (by decide)
  have rev3 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := h202
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause127 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 0 5 6 = false) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 3 5 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 5 7 = 1) (v7 : P.lt 5 0 7 = false) : False := by
  have h206 := k2Parity P 5 0 6 0 3 6 7 <|
    h.k2 5 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 3 5 (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := h206
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause128 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 0 7 = true) : False := by
  have h218 := k2Parity P 5 1 6 0 7 6 7 <|
    h.k2 5 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := h218
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause129 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 0 5 6 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 0 7 = false) : False := by
  have h218 := k2Parity P 5 1 6 0 7 6 7 <|
    h.k2 5 (by decide) 1 6 0 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 5 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have equation := h218
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause130 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 7 4 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  have h224 := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have equation := h224
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause131 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 5 7 = 1) (v5 : P.lt 5 3 7 = false) : False := by
  have h224 := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 5 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have equation := h224
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause132 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.lt 7 4 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 7 = 1) (v6 : P.lt 5 3 7 = false) : False := by
  have h224 := k2Parity P 5 3 6 3 4 6 7 <|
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
  have equation := h224
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause133 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 1 6 = -1) (v3 : P.lt 6 0 1 = true) : False := by
  have h225 := h.k1 6 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h225
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause134 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 2 6 = -1) (v2 : P.lt 6 0 2 = true) : False := by
  have h226 := h.k1 6 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h226
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause135 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 2 6 = -1) : False := by
  have h226 := h.k1 6 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have equation := h226
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1] at equation

private theorem clause136 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 2 6 = 1) (v2 : P.lt 6 0 2 = false) : False := by
  have h226 := h.k1 6 (by decide) 1 0 7 2 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h226
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause137 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 6 0 3 = true) : False := by
  have h234 := k2Parity P 6 0 1 0 3 0 7 <|
    h.k2 6 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := h234
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause138 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.lt 6 0 3 = true) : False := by
  have h234 := k2Parity P 6 0 1 0 3 0 7 <|
    h.k2 6 (by decide) 0 1 0 3 0 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 0 3 (by decide) (by decide) (by decide)
  have equation := h234
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause139 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 6 3 4 = true) : False := by
  have h256 := k2Parity P 6 3 4 3 4 4 5 <|
    h.k2 6 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 6 (by decide)
  have rev2 := P.sgn_anti 4 6 (by decide)
  have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h256
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause140 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 5 7 = -1) (v5 : P.lt 7 3 5 = true) : False := by
  have h265 := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause141 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  have h265 := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause142 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 7 = -1) (v6 : P.lt 7 3 5 = true) : False := by
  have h265 := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause143 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 5 7 = 1) : False := by
  have h265 := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause144 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  have h265 := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause145 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 3 6 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 7 = -1) (v6 : P.lt 7 3 5 = true) : False := by
  have h265 := k2Parity P 7 0 5 0 3 5 6 <|
    h.k2 7 (by decide) 0 5 0 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := h265
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause146 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 5 7 = -1) (v6 : P.lt 7 3 5 = true) : False := by
  have h273 := k2Parity P 7 3 4 3 4 4 5 <|
    h.k2 7 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have rev6 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := h273
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause147 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.lt 7 3 4 = false) (v5 : P.sgn 5 7 = 1) : False := by
  have h273 := k2Parity P 7 3 4 3 4 4 5 <|
    h.k2 7 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h273
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause148 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 7 = 1) (v3 : P.sgn 4 7 = -1) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 5 7 = 1) : False := by
  have h273 := k2Parity P 7 3 4 3 4 4 5 <|
    h.k2 7 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 3 7 (by decide)
  have rev3 := P.sgn_anti 4 7 (by decide)
  have rev4 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 5 7 (by decide)
  have equation := h273
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause149 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.sgn 3 7 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 5 7 = -1) (v5 : P.lt 7 3 5 = false) : False := by
  have h273 := k2Parity P 7 3 4 3 4 4 5 <|
    h.k2 7 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 4 7 (by decide)
  have rev3 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 5 7 (by decide)
  have rev5 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := h273
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause150 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 4 6 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.lt 7 3 4 = true) (v7 : P.sgn 5 7 = -1) : False := by
  have h274 := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.sgn_anti 4 7 (by decide)
  have rev6 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 5 7 (by decide)
  have equation := h274
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause151 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 6 7 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.lt 7 3 4 = false) (v6 : P.sgn 5 7 = 1) (v7 : P.lt 7 3 5 = true) : False := by
  have h274 := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := h274
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause152 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 6 7 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 5 7 = -1) : False := by
  have h274 := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have equation := h274
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation

private theorem clause153 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 6 7 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 4 7 = -1) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 5 7 = 1) (v7 : P.lt 7 3 5 = false) : False := by
  have h274 := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 3 7 (by decide)
  have rev4 := P.sgn_anti 4 7 (by decide)
  have rev5 := P.not_lt 7 3 4 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 7 3 5 (by decide) (by decide) (by decide)
  have equation := h274
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause154 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 6 7 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 4 5 = true) : False := by
  have h275 := k2Parity P 7 4 5 4 5 5 6 <|
    h.k2 7 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 7 (by decide)
  have rev2 := P.sgn_anti 5 7 (by decide)
  have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
  have equation := h275
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex5,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause155 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause28 P h v2 v4 hp v3 v6 v7
  · exact clause27 P h v1 v2 v0 hp v5 v6

private theorem clause156 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 3 2 7 = false) (v2 : P.lt 6 1 3 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 1 3
  · exact clause39 P h hp v5 v4
  · exact clause81 P h v2 hp v0 v3 v4 v6 v5 v1

private theorem clause157 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.sgn 1 6 = 1) : False := by
  rcases P.sgn_val 1 7 (by decide) with hp | hp
  · exact clause23 P h v0 v1 v2 hp
  · exact clause22 P h hp

private theorem clause158 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 1 4 (by decide) with hp | hp
  · exact clause110 P h v2 hp
  · exact clause116 P h v0 v2 hp v3 v1

private theorem clause159 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause121 P h v2 v3 v1 hp
  · exact clause120 P h v2 v3 v1 hp v0

private theorem clause160 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause157 P h v0 v1 hp
  · exact clause133 P h v2 v3 hp v0

private theorem clause161 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause16 P h v0 hp v1 v2 v4 v5
  · exact clause159 P h hp v3 v5 v6

private theorem clause162 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 1
  · exact clause17 P h hp v2 v0 v3 v4 v5
  · exact clause159 P h hp v1 v4 v6

private theorem clause163 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause123 P h v2 hp v0 v3 v1
  · exact clause122 P h v2 hp v3 v1

private theorem clause164 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 5 0 7 = true) (v4 : P.lt 6 1 2 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 6 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause155 P h v0 v1 v2 v4 v5 v7 hp v8
  · exact clause122 P h v6 hp v9 v3

private theorem clause165 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause21 P h v0 v1 v2 hp
  · exact clause128 P h hp v1 v3 v0

private theorem clause166 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 0 5 6
  · exact clause127 P h hp v0 v1 v3 v4 v5 v6 v2
  · exact clause129 P h hp v4 v6 v2

private theorem clause167 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 0 1 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause161 P h v0 v1 hp v2 v5 v6 v8
  · exact clause162 P h hp v2 v3 v4 v6 v7 v8

private theorem clause168 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 6 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause163 P h hp v2 v5 v8
  · exact clause164 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8

private theorem clause169 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause119 P h v1 hp v2
  · exact clause117 P h v1 hp v2 v0

private theorem clause170 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = false) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause139 P h v0 v3 hp v1
  · exact clause118 P h v2 hp v4

private theorem clause171 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 2 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause0 P h v0 v1 hp
  · exact clause34 P h v2 v3 hp

private theorem clause172 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 2 6 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause1 P h v0 v1 hp
  · exact clause34 P h v2 v3 hp

private theorem clause173 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 6 = true) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause72 P h v0 v3 v4 v5 hp v6 v1 v2
  · exact clause34 P h v4 v5 hp

private theorem clause174 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 6 = false) (v1 : P.lt 6 1 3 = true) (v2 : P.lt 6 2 3 = false) (v3 : P.sgn 2 3 = -1) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 7
  · exact clause156 P h v0 hp v1 v2 v3 v4 v5
  · exact clause34 P h v3 v4 hp

private theorem clause175 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 5 = false) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 1 3 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause77 P h v4 hp v0 v5 v1 v6 v7 v9 v2 v10 v3
  · exact clause174 P h v1 hp v6 v7 v8 v10

private theorem clause176 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 5 = false) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 1 3 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause78 P h v4 hp v0 v1 v5 v6 v8 v2 v9 v3
  · exact clause174 P h v1 hp v5 v6 v7 v9

private theorem clause177 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 5 = false) (v3 : P.lt 3 2 6 = false) (v4 : P.lt 5 1 3 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause79 P h v4 hp v0 v5 v1 v6 v7 v9 v2 v10 v3
  · exact clause174 P h v1 hp v6 v7 v8 v10

private theorem clause178 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 2 3 6 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 5 1 3 = true) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 3
  · exact clause80 P h v3 hp v0 v1 v4 v5 v7 v8 v2
  · exact clause174 P h v1 hp v4 v5 v6 v8

private theorem clause179 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 6 0 3 = false) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause38 P h v3 v5 v0 v4 hp v7 v9 v10
  · exact clause173 P h hp v1 v2 v6 v7 v8 v10

private theorem clause180 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 5 1 3 = false) (v5 : P.lt 5 2 3 = true) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause175 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9 v10
  · exact clause173 P h hp v2 v3 v6 v7 v8 v10

private theorem clause181 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 5 1 3 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause176 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9
  · exact clause173 P h hp v2 v3 v5 v6 v7 v9

private theorem clause182 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 2 6 = false) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 5 1 3 = true) (v5 : P.lt 5 2 3 = false) (v6 : P.lt 6 2 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause177 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9 v10
  · exact clause173 P h hp v2 v3 v6 v7 v8 v10

private theorem clause183 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 2 6 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = true) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 6
  · exact clause178 P h v0 hp v1 v3 v4 v5 v6 v7 v8
  · exact clause173 P h hp v1 v2 v4 v5 v6 v8

private theorem clause184 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause179 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause172 P h hp v1 v6 v7

private theorem clause185 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 2 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause180 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause172 P h hp v2 v6 v7

private theorem clause186 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause181 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8
  · exact clause172 P h hp v2 v5 v6

private theorem clause187 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause182 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause172 P h hp v2 v6 v7

private theorem clause188 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 1 3 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 6
  · exact clause183 P h v0 hp v1 v2 v3 v4 v5 v6 v7
  · exact clause172 P h hp v1 v4 v5

private theorem clause189 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 2 3 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause184 P h v0 v1 v2 v3 v5 hp v6 v7 v8 v9
  · exact clause10 P h v4 hp v5

private theorem clause190 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause185 P h v0 v1 v2 v3 v4 hp v7 v8 v9 v10
  · exact clause10 P h v5 hp v6

private theorem clause191 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause186 P h v0 v1 v2 v3 hp v6 v7 v8 v9
  · exact clause10 P h v4 hp v5

private theorem clause192 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 3 2 5 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause187 P h v0 v1 v2 v3 v4 hp v7 v8 v9 v10
  · exact clause10 P h v5 hp v6

private theorem clause193 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 1 3 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause188 P h v0 v1 v2 hp v5 v6 v7 v8
  · exact clause10 P h v3 hp v4

private theorem clause194 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause9 P h hp v0 v1
  · exact clause160 P h hp v0 v2 v3

private theorem clause195 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause9 P h hp v3 v4
  · exact clause167 P h v0 v1 v2 hp v4 v5 v6 v7 v8

private theorem clause196 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause18 P h hp v1 v2
  · exact clause8 P h hp v0 v1

private theorem clause197 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause18 P h hp v1 v2
  · exact clause160 P h hp v0 v2 v3

private theorem clause198 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause29 P h v1 v0 hp
  · exact clause134 P h v2 hp v1

private theorem clause200 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause29 P h v1 v0 hp
  · exact clause135 P h v2 hp

private theorem clause201 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause136 P h v1 hp v0
  · exact clause135 P h v1 hp

private theorem clause202 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause168 P h v0 v1 v2 v3 v4 v5 v7 hp v8
  · exact clause135 P h v6 hp

private theorem clause203 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 5 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause36 P h v3 v0 v1 v4 v6 hp
  · exact clause171 P h hp v2 v4 v5

private theorem clause204 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 2 3 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause37 P h v3 v0 v1 v4 v5 v7 hp
  · exact clause171 P h hp v2 v5 v6

private theorem clause205 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.sgn 2 3 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause73 P h v3 v0 v1 v4 v6 hp
  · exact clause171 P h hp v2 v4 v5

private theorem clause206 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause190 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause171 P h hp v1 v7 v8

private theorem clause207 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause191 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause171 P h hp v1 v6 v7

private theorem clause208 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 5 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 1 3 = true) (v4 : P.lt 5 2 3 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 2 5
  · exact clause192 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause171 P h hp v1 v7 v8

private theorem clause209 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause154 P h hp v6 v7 v4
  · exact clause151 P h v0 v1 hp v5 v6 v2 v7 v3

private theorem clause210 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 4 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause169 P h hp v4 v6
  · exact clause150 P h v0 v2 v1 hp v5 v6 v3 v7

private theorem clause211 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 4 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause169 P h hp v3 v5
  · exact clause152 P h v0 v1 hp v4 v5 v2 v6

private theorem clause212 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.lt 7 4 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 6 7
  · exact clause169 P h hp v4 v6
  · exact clause153 P h v0 v1 hp v5 v6 v2 v7 v3

private theorem clause213 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause5 P h hp v0 v1
  · exact clause15 P h hp v1 v2

private theorem clause214 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = 1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause13 P h hp v1 v2
  · exact clause4 P h hp v0 v1

private theorem clause216 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 4 0 1
  · exact clause195 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause14 P h hp v0 v4

private theorem clause217 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 5 1 3 = false) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause74 P h v4 v0 v1 hp v7 v9
  · exact clause206 P h v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10

private theorem clause218 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 5 0 3 = true) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause189 P h v1 v3 v4 hp v5 v6 v7 v8 v9 v10
  · exact clause204 P h v0 v1 v2 v4 hp v7 v8 v9

private theorem clause219 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 5 1 3 = true) (v5 : P.lt 6 0 2 = true) (v6 : P.lt 6 0 3 = false) (v7 : P.sgn 2 3 = -1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = -1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 2 3
  · exact clause208 P h v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10
  · exact clause76 P h v4 v0 v1 hp v7 v9

private theorem clause220 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause205 P h v0 v1 v2 hp v6 v7 v8
  · exact clause193 P h v1 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause221 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 2 3 5 = true) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause207 P h v1 v2 v3 hp v4 v5 v6 v7 v8 v9
  · exact clause75 P h hp v0 v1 v6 v8

private theorem clause222 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 2 3 5 = false) (v2 : P.lt 3 5 7 = true) (v3 : P.lt 3 6 7 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 1 3
  · exact clause217 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9
  · exact clause219 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9

private theorem clause223 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause35 P h v3 v0 hp v6 v8
  · exact clause220 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9

private theorem clause224 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause203 P h v0 hp v1 v3 v6 v7 v8
  · exact clause221 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9

private theorem clause225 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 2 3 = -1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = -1) (v9 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 5
  · exact clause222 P h v0 hp v1 v2 v4 v5 v6 v7 v8 v9
  · exact clause218 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause226 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause25 P h v1 v0 hp v2

private theorem clause227 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause26 P h v1 v0 hp v2

private theorem clause228 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause30 P h v1 hp v2 v0

private theorem clause229 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause31 P h v0 hp v1

private theorem clause230 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause32 P h v0 hp v1

private theorem clause231 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause33 P h hp v0

private theorem clause232 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause223 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8

private theorem clause233 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause224 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8

private theorem clause234 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 2 3 4 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 0 3 = true) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = -1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause24 P h hp
  · exact clause225 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8

private theorem clause235 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause112 P h hp v1 v2
  · exact clause158 P h hp v0 v1 v2

private theorem clause236 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause112 P h hp v1 v2
  · exact clause228 P h hp v0 v2

private theorem clause238 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 0 3 = false) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause232 P h hp v0 v1 v3 v4 v5 v8 v9 v10
  · exact clause113 P h hp v6 v7 v2

private theorem clause242 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 2 3 4
  · exact clause233 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause234 P h hp v0 v1 v2 v3 v4 v5 v6 v7

private theorem clause246 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause202 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause230 P h hp v6

private theorem clause247 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause213 P h hp v0 v1
  · exact clause227 P h hp v0 v2

private theorem clause248 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause226 P h hp v0 v2
  · exact clause214 P h hp v0 v1

private theorem clause249 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause194 P h hp v0 v1 v2
  · exact clause198 P h hp v0 v1

private theorem clause250 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause197 P h hp v0 v1 v2
  · exact clause196 P h hp v0 v1

private theorem clause251 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause216 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause200 P h hp v2 v5

private theorem clause253 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause246 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause200 P h hp v2 v4

private theorem clause254 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 7 = 1) (v9 : P.sgn 3 5 = 1) (v10 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause201 P h hp v6
  · exact clause238 P h v0 v1 v2 v3 hp v4 v5 v7 v8 v9 v10

private theorem clause256 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause201 P h hp v4
  · exact clause242 P h v0 v1 v2 hp v3 v5 v6 v7

private theorem clause257 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 3 5 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause201 P h hp v4
  · exact clause251 P h v0 v1 hp v2 v3 v4 v5

private theorem clause258 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause201 P h hp v3
  · exact clause253 P h v0 v1 hp v2 v3 v4 v5

private theorem clause262 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause250 P h hp v0 v1
  · exact clause249 P h hp v0 v1

private theorem clause263 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause165 P h v1 v3 hp v5
  · exact clause137 P h v0 hp v4 v2

private theorem clause264 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause257 P h v1 v2 v4 v5 hp v6
  · exact clause137 P h v0 hp v7 v3

private theorem clause265 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause258 P h v1 v2 v4 hp v5 v7
  · exact clause137 P h v0 hp v6 v3

private theorem clause266 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause138 P h v0 hp v2 v1
  · exact clause262 P h hp v2

private theorem clause267 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause165 P h v0 v1 hp v3
  · exact clause262 P h hp v2

private theorem clause268 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 3 7 = 1) (v8 : P.sgn 3 5 = 1) (v9 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause254 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8 v9
  · exact clause262 P h hp v9

private theorem clause270 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause256 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause262 P h hp v6

private theorem clause271 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause257 P h v0 v1 v2 v3 hp v4
  · exact clause262 P h hp v5

private theorem clause272 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause258 P h v0 v1 v2 hp v3 v5
  · exact clause262 P h hp v4

private theorem clause273 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause12 P h v3 hp v4
  · exact clause131 P h v0 v1 hp v5 v6 v2

private theorem clause274 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause12 P h v2 hp v3
  · exact clause209 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause275 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause130 P h v0 v1 hp v4 v5
  · exact clause11 P h v2 hp v3

private theorem clause276 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause132 P h v0 v1 v4 hp v5 v6 v2
  · exact clause11 P h v3 hp v4

private theorem clause277 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause170 P h v0 v1 hp v4 v5
  · exact clause11 P h v2 hp v3

private theorem clause279 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause210 P h v0 v1 v2 v3 hp v5 v6 v7
  · exact clause11 P h v3 hp v4

private theorem clause280 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause211 P h v0 v1 v2 hp v4 v5 v6
  · exact clause11 P h v2 hp v3

private theorem clause281 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 4 5
  · exact clause212 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause11 P h v2 hp v3

private theorem clause282 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause229 P h v0 hp
  · exact clause235 P h v0 v1 hp

private theorem clause283 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause265 P h v0 v1 v2 v3 v5 hp v6 v7
  · exact clause236 P h v1 v4 hp

private theorem clause284 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 6 0 3 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 3 7 = 1) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause268 P h v0 v1 v2 v3 v4 v5 hp v6 v7 v8
  · exact clause236 P h v2 v5 hp

private theorem clause285 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause272 P h v0 v1 v3 hp v4 v5
  · exact clause236 P h v0 v2 hp

private theorem clause286 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause229 P h v0 hp
  · exact clause247 P h v0 v1 hp

private theorem clause287 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause111 P h v1 hp v0 v2
  · exact clause248 P h v0 v1 hp

private theorem clause288 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause265 P h v0 v1 v2 v3 v5 hp v6 v7
  · exact clause248 P h v1 v4 hp

private theorem clause289 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause272 P h v0 v1 v3 hp v4 v5
  · exact clause248 P h v0 v2 hp

private theorem clause291 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause264 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause282 P h hp v3

private theorem clause292 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause271 P h hp v0 v1 v2 v3 v4
  · exact clause282 P h hp v1

private theorem clause293 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause283 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause282 P h hp v3

private theorem clause294 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause284 P h v0 v1 hp v2 v3 v4 v5 v6 v7
  · exact clause282 P h hp v4

private theorem clause295 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause285 P h hp v0 v1 v2 v3 v4
  · exact clause282 P h hp v1

private theorem clause296 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause287 P h hp v0 v1
  · exact clause286 P h hp v0

private theorem clause297 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause288 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause286 P h hp v3

private theorem clause298 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause289 P h hp v0 v1 v2 v3 v4
  · exact clause286 P h hp v1

private theorem clause299 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause115 P h v1 hp v3
  · exact clause19 P h v0 hp v2

private theorem clause300 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause296 P h hp v2
  · exact clause19 P h v0 hp v1

private theorem clause304 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 7 3 4 = false) (v1 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause296 P h hp v1
  · exact clause114 P h v0 hp v1

private theorem clause305 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause20 P h v1 hp v3
  · exact clause291 P h v0 v1 v2 hp v3 v4 v5

private theorem clause306 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause20 P h v0 hp v1
  · exact clause292 P h v0 hp v1 v2 v3

private theorem clause309 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause297 P h v0 v1 v2 hp v3 v4 v5
  · exact clause293 P h v0 v1 v2 hp v3 v4 v5

private theorem clause312 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause296 P h hp v7
  · exact clause294 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause315 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause298 P h v0 hp v1 v2 v3
  · exact clause295 P h v0 hp v1 v2 v3

private theorem clause316 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 0 7 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause125 P h v1 v5 hp v6 v2 v7 v3 v4
  · exact clause166 P h v0 v1 v3 v5 hp v6 v7

private theorem clause322 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause309 P h v0 v1 v2 hp v3 v4
  · exact clause263 P h v0 v1 v2 hp v3 v4

private theorem clause326 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause315 P h v0 hp v1 v2
  · exact clause267 P h v0 hp v1 v2

private theorem clause327 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause124 P h v0 v5 hp v6 v2 v8 v3
  · exact clause305 P h v1 v2 v4 hp v6 v7

private theorem clause328 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause126 P h v0 hp v5 v2 v7 v3
  · exact clause305 P h v1 v2 v4 hp v5 v6

private theorem clause329 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause299 P h v1 v3 hp v6
  · exact clause305 P h v0 v1 v2 hp v4 v5

private theorem clause330 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause300 P h v1 hp v5
  · exact clause305 P h v0 v1 v2 hp v3 v4

private theorem clause331 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause124 P h v0 v3 hp v4 v1 v6 v2
  · exact clause306 P h v1 hp v4 v5

private theorem clause333 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 4 7 = -1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause299 P h v0 v1 hp v4
  · exact clause306 P h v0 hp v2 v3

private theorem clause334 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 0 5 (by decide) with hp | hp
  · exact clause300 P h v0 hp v3
  · exact clause306 P h v0 hp v1 v2

private theorem clause335 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause6 P h v2 v3 hp
  · exact clause143 P h hp v0 v1 v4 v5

private theorem clause336 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause6 P h v2 v3 hp
  · exact clause144 P h hp v0 v3 v1 v4 v5

private theorem clause337 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause6 P h v2 v3 hp
  · exact clause145 P h hp v0 v3 v1 v5 v6 v4

private theorem clause338 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause6 P h v1 v2 hp
  · exact clause322 P h v0 hp v3 v4 v5

private theorem clause339 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause6 P h v0 v1 hp
  · exact clause326 P h hp v2 v3

private theorem clause341 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause140 P h hp v0 v1 v4 v6 v3
  · exact clause322 P h v1 hp v2 v5 v6

private theorem clause343 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause141 P h hp v0 v3 v1 v4 v5
  · exact clause7 P h v2 v3 hp

private theorem clause344 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause142 P h hp v0 v3 v1 v5 v6 v4
  · exact clause7 P h v2 v3 hp

private theorem clause346 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 0 7
  · exact clause316 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause7 P h v2 v3 hp

private theorem clause348 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause82 P h hp v5 v6 v0
  · exact clause88 P h hp v2 v1 v3 v5 v6 v4

private theorem clause349 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause82 P h hp v5 v6 v0
  · exact clause93 P h hp v2 v1 v3 v5 v6 v4

private theorem clause350 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause82 P h hp v4 v5 v0
  · exact clause96 P h hp v2 v1 v4 v5 v3

private theorem clause351 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause82 P h hp v3 v4 v0
  · exact clause277 P h v0 hp v1 v2 v4 v5

private theorem clause352 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v6 v7
  · exact clause89 P h hp v3 v2 v4 v6 v7 v0 v5 v1

private theorem clause353 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v6 v7
  · exact clause90 P h hp v3 v2 v4 v6 v7 v0 v5 v1

private theorem clause354 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v6 v7
  · exact clause91 P h hp v3 v2 v4 v6 v7 v0 v5 v1

private theorem clause355 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v6 v7
  · exact clause92 P h hp v3 v2 v4 v6 v7 v0 v5 v1

private theorem clause356 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v6 v7
  · exact clause94 P h hp v3 v2 v4 v6 v7 v0 v5 v1

private theorem clause357 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 7 = 1) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v6 v7
  · exact clause95 P h hp v3 v2 v4 v6 v7 v0 v5 v1

private theorem clause358 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v5 v6
  · exact clause97 P h hp v3 v2 v5 v6 v0 v4 v1

private theorem clause359 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v5 v6
  · exact clause98 P h hp v3 v2 v5 v6 v0 v4 v1

private theorem clause360 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 7 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause83 P h hp v3 v4
  · exact clause277 P h v0 hp v1 v2 v4 v5

private theorem clause362 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause85 P h hp v2 v1 v3 v5 v6 v4
  · exact clause84 P h hp v5 v6 v0

private theorem clause363 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 3 7 = 1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause86 P h hp v2 v1 v4 v5 v3
  · exact clause84 P h hp v4 v5 v0

private theorem clause364 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause87 P h hp v2 v1 v3 v5 v6 v4
  · exact clause84 P h hp v5 v6 v0

private theorem clause365 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause40 P h v0 v1 v2 hp v3
  · exact clause231 P h hp

private theorem clause366 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause41 P h v0 v2 v3 v1 hp v4
  · exact clause231 P h hp

private theorem clause367 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause42 P h v0 v2 v3 v1 hp v4
  · exact clause231 P h hp

private theorem clause368 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause43 P h v1 v3 v4 v2 hp v5 v0
  · exact clause231 P h hp

private theorem clause369 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause44 P h v1 v2 v3 hp v4 v0
  · exact clause231 P h hp

private theorem clause370 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause45 P h v1 v3 v4 v2 hp v5 v0
  · exact clause231 P h hp

private theorem clause371 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause46 P h v0 v2 v3 v1 hp v4
  · exact clause231 P h hp

private theorem clause372 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause47 P h v1 v2 v3 hp v4 v0
  · exact clause231 P h hp

private theorem clause373 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause48 P h v0 v1 v2 hp v3
  · exact clause231 P h hp

private theorem clause374 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause49 P h v1 v3 v4 v2 hp v5 v0
  · exact clause231 P h hp

private theorem clause375 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause50 P h v0 v2 v3 v1 hp v4
  · exact clause231 P h hp

private theorem clause376 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause51 P h v1 v2 v3 hp v4 v0 v5
  · exact clause231 P h hp

private theorem clause377 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause52 P h v0 v2 v3 v1 hp v4 v5
  · exact clause231 P h hp

private theorem clause378 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause53 P h v1 v3 v4 v2 hp v5 v0 v6
  · exact clause231 P h hp

private theorem clause379 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause54 P h v1 v2 v3 hp v4 v5 v0
  · exact clause231 P h hp

private theorem clause380 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause55 P h v2 v3 v4 hp v5 v0 v6 v1
  · exact clause231 P h hp

private theorem clause381 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause56 P h v2 v3 v4 hp v5 v0 v6 v1
  · exact clause231 P h hp

private theorem clause382 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause57 P h v1 v3 v4 v2 hp v5 v6 v0
  · exact clause231 P h hp

private theorem clause383 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause58 P h v2 v4 v5 v3 hp v6 v0 v7 v1
  · exact clause231 P h hp

private theorem clause384 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause59 P h v2 v4 v5 v3 hp v6 v0 v7 v1
  · exact clause231 P h hp

private theorem clause385 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause60 P h v2 v4 v5 v3 hp v6 v0 v7 v1
  · exact clause231 P h hp

private theorem clause386 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause61 P h v2 v4 v5 v3 hp v6 v0 v7 v1
  · exact clause231 P h hp

private theorem clause387 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 6 0 3 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause62 P h v1 v2 v3 hp v4 v0 v5
  · exact clause231 P h hp

private theorem clause388 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause63 P h v1 v3 v4 v2 hp v5 v0 v6
  · exact clause231 P h hp

private theorem clause389 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause64 P h v2 v3 v4 hp v5 v0 v6 v1
  · exact clause231 P h hp

private theorem clause390 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause65 P h v2 v3 v4 hp v5 v0 v6 v1
  · exact clause231 P h hp

private theorem clause391 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause66 P h v2 v4 v5 v3 hp v6 v0 v7 v1
  · exact clause231 P h hp

private theorem clause392 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause67 P h v2 v4 v5 v3 hp v6 v0 v7 v1
  · exact clause231 P h hp

private theorem clause393 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 6 0 3 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause68 P h v1 v3 v4 v2 hp v5 v6 v0
  · exact clause231 P h hp

private theorem clause394 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 6 0 3 = false) (v1 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause69 P h v0 hp v1
  · exact clause231 P h hp

private theorem clause395 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 6 0 3 = false) (v2 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause70 P h v1 hp v2 v0
  · exact clause231 P h hp

private theorem clause396 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 6 0 3 = true) (v2 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause71 P h v1 hp v2 v0
  · exact clause231 P h hp

private theorem clause397 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause99 P h v2 v3 v4 v0 hp v1
  · exact clause231 P h hp

private theorem clause398 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause100 P h v2 v3 v4 v0 hp v1
  · exact clause231 P h hp

private theorem clause399 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause101 P h v3 v4 v5 v0 hp v1 v2
  · exact clause231 P h hp

private theorem clause400 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause102 P h v2 v3 v4 v0 hp v1
  · exact clause231 P h hp

private theorem clause401 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause103 P h v2 v3 v4 v5 v0 hp v1
  · exact clause231 P h hp

private theorem clause402 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause104 P h v2 v3 v4 v5 v0 hp v1
  · exact clause231 P h hp

private theorem clause403 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause105 P h v1 v2 v3 v4 v0 hp
  · exact clause231 P h hp

private theorem clause404 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause106 P h v1 v2 v3 v4 v0 hp
  · exact clause231 P h hp

private theorem clause405 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause107 P h v2 v3 v4 v5 v0 hp v1
  · exact clause231 P h hp

private theorem clause406 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause108 P h v3 v4 v5 v6 v0 hp v1 v2
  · exact clause231 P h hp

private theorem clause407 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause109 P h v2 v3 v4 v5 v0 hp v1
  · exact clause231 P h hp

private theorem clause408 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause146 P h v0 v1 hp v4 v2 v5 v3
  · exact clause231 P h hp

private theorem clause409 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause147 P h v0 v1 hp v3 v2 v4
  · exact clause231 P h hp

private theorem clause410 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause148 P h v0 v1 hp v3 v2 v4
  · exact clause231 P h hp

private theorem clause411 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 4 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause149 P h v0 hp v3 v1 v4 v2
  · exact clause231 P h hp

private theorem clause412 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause270 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause413 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause274 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause414 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause279 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause231 P h hp

private theorem clause415 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause280 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause416 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause281 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause418 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause312 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause231 P h hp

private theorem clause419 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause335 P h v0 v1 v2 v3 hp v4
  · exact clause231 P h hp

private theorem clause420 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause336 P h v0 v1 v2 v3 hp v4
  · exact clause231 P h hp

private theorem clause421 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause337 P h v0 v1 v2 v3 v4 hp v5
  · exact clause231 P h hp

private theorem clause423 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause341 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause425 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause343 P h v0 v1 v2 v3 hp v4
  · exact clause231 P h hp

private theorem clause426 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause344 P h v0 v1 v2 v3 v4 hp v5
  · exact clause231 P h hp

private theorem clause429 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause348 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause430 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause349 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause431 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause350 P h v0 v1 v2 hp v3 v4
  · exact clause231 P h hp

private theorem clause432 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause352 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause231 P h hp

private theorem clause433 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause353 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause231 P h hp

private theorem clause434 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause354 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause231 P h hp

private theorem clause435 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause355 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause231 P h hp

private theorem clause436 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause356 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause231 P h hp

private theorem clause437 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause357 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause231 P h hp

private theorem clause438 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause358 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause439 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause359 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause440 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause362 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause441 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause363 P h v0 v1 v2 hp v3 v4
  · exact clause231 P h hp

private theorem clause442 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause364 P h v0 v1 v2 v3 hp v4 v5
  · exact clause231 P h hp

private theorem clause443 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 6 0 3 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause304 P h v3 hp
  · exact clause329 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause444 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 7 3 4 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause304 P h v1 hp
  · exact clause333 P h v0 v1 v2 v3 hp

private theorem clause445 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause304 P h v2 hp
  · exact clause408 P h v0 v1 v2 v3 hp v4

private theorem clause446 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause304 P h v2 hp
  · exact clause409 P h v0 v1 v2 hp v3

private theorem clause447 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 6 0 3 = true) (v5 : P.lt 7 3 4 = true) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause330 P h v1 v2 v4 v6 v7 hp
  · exact clause410 P h v0 v3 v5 hp v8

private theorem clause448 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause334 P h v1 v4 v5 hp
  · exact clause410 P h v0 v2 v3 hp v6

private theorem clause450 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause304 P h v2 hp
  · exact clause413 P h v0 v1 v2 v3 hp v4

private theorem clause453 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause351 P h v0 v4 v5 v6 v7 hp
  · exact clause414 P h v1 v2 v3 v4 v5 hp v8

private theorem clause454 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause360 P h v0 v4 v5 v6 v7 hp
  · exact clause414 P h v1 v2 v3 v4 v5 hp v8

private theorem clause458 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause411 P h v0 v2 v3 hp v4
  · exact clause415 P h v0 v1 v2 v3 hp v4

private theorem clause459 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause334 P h v2 v5 v6 hp
  · exact clause416 P h v0 v1 v3 v4 hp v7

private theorem clause461 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause360 P h v0 v3 v4 v5 v6 hp
  · exact clause416 P h v1 v2 v3 v4 hp v7

private theorem clause462 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 6 0 3 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 7 (by decide) with hp | hp
  · exact clause418 P h v0 v1 v2 v3 v6 v7 hp
  · exact clause416 P h v0 v1 v4 v5 hp v8

private theorem clause465 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause376 P h v0 v2 hp v3 v4 v5
  · exact clause396 P h v1 hp v5

private theorem clause467 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause377 P h v1 v2 hp v3 v4 v5
  · exact clause396 P h v0 hp v5

private theorem clause469 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause378 P h v0 v2 v3 hp v4 v5 v6
  · exact clause396 P h v1 hp v6

private theorem clause471 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause387 P h v0 v2 hp v3 v4 v5
  · exact clause396 P h v1 hp v5

private theorem clause473 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause388 P h v0 v2 v3 hp v4 v5 v6
  · exact clause396 P h v1 hp v6

private theorem clause474 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v6
  · exact clause327 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause475 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v5
  · exact clause328 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause476 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v3
  · exact clause338 P h v0 v1 v2 hp v3 v4

private theorem clause477 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v4
  · exact clause379 P h v0 v1 hp v2 v3 v4

private theorem clause478 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v5
  · exact clause380 P h v0 v1 v2 hp v3 v4 v5

private theorem clause479 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v5
  · exact clause381 P h v0 v1 v2 hp v3 v4 v5

private theorem clause480 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v5
  · exact clause382 P h v0 v1 v2 hp v3 v4 v5

private theorem clause481 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v6
  · exact clause383 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause482 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v6
  · exact clause384 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause483 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v6
  · exact clause385 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause484 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v6
  · exact clause386 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause485 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v5
  · exact clause389 P h v0 v1 v2 hp v3 v4 v5

private theorem clause486 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v5
  · exact clause390 P h v0 v1 v2 hp v3 v4 v5

private theorem clause487 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v6
  · exact clause391 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause488 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v6
  · exact clause392 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause489 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v5
  · exact clause393 P h v0 v1 v2 hp v3 v4 v5

private theorem clause490 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 6 = -1) (v4 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v3
  · exact clause423 P h v0 v1 hp v2 v3 v4

private theorem clause491 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v4
  · exact clause443 P h v0 v1 hp v2 v3 v4

private theorem clause492 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause394 P h hp v6
  · exact clause447 P h v0 v1 v2 v3 hp v4 v5 v6 v7

private theorem clause494 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 6 7 = false) (v1 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause395 P h v0 hp v1
  · exact clause266 P h v0 hp v1

private theorem clause495 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause412 P h v0 v1 v2 hp v3 v4
  · exact clause396 P h v1 hp v4

private theorem clause496 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 0 3
  · exact clause462 P h v0 v1 v2 hp v3 v4 v5 v6 v7
  · exact clause396 P h v1 hp v6

private theorem clause499 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause448 P h v0 v1 v2 v3 v5 v6 hp
  · exact clause331 P h v0 v1 v2 v4 v5 v6 hp

private theorem clause501 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = false) (v4 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause446 P h v0 v2 v3 hp
  · exact clause339 P h v1 v2 v4 hp

private theorem clause503 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause450 P h v0 v1 v4 v5 hp
  · exact clause421 P h v0 v1 v2 v3 v5 hp

private theorem clause505 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause450 P h v0 v1 v4 v5 hp
  · exact clause426 P h v0 v1 v2 v3 v5 hp

private theorem clause508 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause446 P h v0 v1 v2 hp
  · exact clause445 P h v0 v1 v2 v3 hp

private theorem clause509 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause275 P h v0 v1 v4 v5 v6 hp
  · exact clause453 P h v0 v1 v2 v3 v4 v5 v6 v7 hp

private theorem clause510 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 5 0 3 = false) (v4 : P.lt 5 3 7 = false) (v5 : P.lt 7 3 4 = true) (v6 : P.lt 7 3 5 = false) (v7 : P.sgn 3 5 = 1) (v8 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause346 P h v0 v1 v3 v4 v6 v7 hp
  · exact clause454 P h v0 v1 v2 v4 v5 v6 v7 v8 hp

private theorem clause511 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause276 P h v0 v1 v3 v4 v5 v6 hp
  · exact clause458 P h v1 v2 v4 v5 hp

private theorem clause512 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause459 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause458 P h v0 v1 v3 v4 hp

private theorem clause514 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = true) (v2 : P.lt 3 6 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause461 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause458 P h v1 v2 v3 v4 hp

private theorem clause515 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause496 P h v0 v1 v2 v3 v4 v5 v6 hp
  · exact clause458 P h v0 v1 v3 v4 hp

private theorem clause516 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause492 P h v0 v1 v2 v3 v4 v6 v7 hp
  · exact clause474 P h v0 v1 v2 v3 v5 v6 v7 hp

private theorem clause517 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause425 P h v0 v1 v2 v3 hp
  · exact clause475 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause518 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause419 P h v0 v1 v2 v3 hp
  · exact clause476 P h v1 v2 v3 v4 hp

private theorem clause519 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause420 P h v0 v1 v2 v3 hp
  · exact clause476 P h v1 v2 v3 v4 hp

private theorem clause520 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = false) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause273 P h v0 v1 v3 v4 v5 v6 hp
  · exact clause490 P h v1 v2 v5 v7 hp

private theorem clause521 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = true) (v6 : P.sgn 3 5 = -1) (v7 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause492 P h v0 v1 v2 v3 v4 v6 v7 hp
  · exact clause490 P h v0 v1 v5 v7 hp

private theorem clause522 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause3 P h hp v1 v0
  · exact clause402 P h hp v0 v2 v3 v4 v5

private theorem clause524 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause3 P h hp v1 v0
  · exact clause433 P h hp v0 v2 v3 v4 v5 v6

private theorem clause525 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause3 P h hp v1 v0
  · exact clause437 P h hp v0 v2 v3 v4 v5 v6

private theorem clause526 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause3 P h hp v1 v0
  · exact clause439 P h hp v0 v2 v3 v4 v5

private theorem clause530 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause397 P h hp v0 v1 v4 v5
  · exact clause440 P h hp v1 v2 v3 v4 v5

private theorem clause531 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause397 P h hp v0 v1 v4 v5
  · exact clause442 P h hp v1 v2 v3 v4 v5

private theorem clause532 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause399 P h hp v0 v1 v2 v3 v4
  · exact clause2 P h hp v1 v0

private theorem clause533 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause400 P h hp v1 v2 v3 v4
  · exact clause2 P h hp v1 v0

private theorem clause536 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause401 P h hp v0 v1 v3 v4 v5
  · exact clause441 P h hp v1 v2 v4 v5

private theorem clause538 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause403 P h hp v0 v1 v2 v3
  · exact clause404 P h hp v0 v1 v2 v3

private theorem clause539 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause405 P h hp v0 v1 v3 v4 v5
  · exact clause441 P h hp v1 v2 v4 v5

private theorem clause540 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause406 P h hp v0 v1 v2 v3 v4 v5
  · exact clause2 P h hp v1 v0

private theorem clause541 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause407 P h hp v1 v2 v3 v4 v5
  · exact clause2 P h hp v1 v0

private theorem clause543 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause429 P h hp v1 v2 v3 v4 v5
  · exact clause398 P h hp v0 v1 v4 v5

private theorem clause545 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause430 P h hp v1 v2 v3 v4 v5
  · exact clause398 P h hp v0 v1 v4 v5

private theorem clause546 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause431 P h hp v2 v3 v4 v5
  · exact clause2 P h hp v1 v0

private theorem clause547 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 4 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause431 P h hp v1 v2 v4 v5
  · exact clause402 P h hp v0 v1 v3 v4 v5

private theorem clause548 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause432 P h hp v0 v2 v3 v4 v5 v6
  · exact clause2 P h hp v1 v0

private theorem clause549 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause436 P h hp v0 v2 v3 v4 v5 v6
  · exact clause2 P h hp v1 v0

private theorem clause550 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 4 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause438 P h hp v0 v2 v3 v4 v5
  · exact clause2 P h hp v1 v0

private theorem clause552 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause509 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause398 P h hp v0 v2 v5 v6

private theorem clause553 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 4 = true) (v5 : P.lt 7 3 5 = false) (v6 : P.sgn 3 5 = 1) (v7 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause510 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause435 P h hp v0 v3 v4 v5 v6 v7

private theorem clause554 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause514 P h hp v0 v1 v3 v4 v5 v6
  · exact clause511 P h hp v0 v1 v2 v3 v4 v5

private theorem clause555 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 4 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause520 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause434 P h hp v0 v2 v3 v4 v5 v6

private theorem clause556 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause365 P h v2 hp v3 v4
  · exact clause515 P h v0 v1 v2 hp v3 v4 v5

private theorem clause557 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause365 P h v2 hp v4 v5
  · exact clause553 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause558 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause365 P h v2 hp v4 v5
  · exact clause554 P h v0 v1 v3 hp v4 v5 v6

private theorem clause559 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause366 P h v2 v3 hp v4 v5
  · exact clause526 P h v0 v1 v3 hp v5 v6

private theorem clause561 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause369 P h v0 v1 hp v3 v4
  · exact clause531 P h v0 v2 hp v3 v4 v5

private theorem clause562 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause369 P h v0 v1 hp v3 v4
  · exact clause547 P h v0 v2 hp v3 v4 v5

private theorem clause563 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause370 P h v0 v1 v2 hp v3 v4
  · exact clause545 P h v0 v2 hp v3 v4 v5

private theorem clause564 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause371 P h v2 v3 hp v4 v5
  · exact clause525 P h v0 v1 v3 hp v4 v5 v6

private theorem clause565 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause371 P h v2 v3 hp v4 v5
  · exact clause549 P h v0 v1 v3 hp v4 v5 v6

private theorem clause566 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause444 P h v1 hp v4 v5
  · exact clause368 P h v0 v1 v2 hp v3 v4

private theorem clause567 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause444 P h v1 hp v4 v5
  · exact clause499 P h v0 v1 v2 hp v3 v4 v5

private theorem clause568 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause444 P h v2 hp v4 v5
  · exact clause512 P h v0 v1 v2 hp v3 v4 v5

private theorem clause570 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause491 P h v1 v2 hp v5 v6
  · exact clause516 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause571 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause491 P h v1 v2 hp v5 v6
  · exact clause521 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause572 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause491 P h v1 v2 hp v5 v6
  · exact clause545 P h v0 v3 hp v4 v5 v6

private theorem clause575 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause501 P h v0 v1 v2 hp v5
  · exact clause372 P h v0 v1 hp v3 v4

private theorem clause576 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause501 P h v0 v1 v2 hp v5
  · exact clause373 P h v1 hp v3 v4

private theorem clause578 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = true) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause503 P h v0 v1 v2 v3 hp v4
  · exact clause375 P h v2 v3 hp v4 v5

private theorem clause579 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause505 P h v0 v1 v2 v3 hp v4
  · exact clause367 P h v2 v3 hp v4 v5

private theorem clause580 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause508 P h v0 v2 hp v3
  · exact clause375 P h v1 v2 hp v3 v4

private theorem clause581 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause508 P h v0 v2 hp v3
  · exact clause546 P h v0 v1 v2 hp v4 v5

private theorem clause582 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause508 P h v0 v2 hp v3
  · exact clause550 P h v0 v1 v2 hp v4 v5

private theorem clause583 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause524 P h v0 v1 v3 hp v4 v5 v6
  · exact clause373 P h v2 hp v4 v5

private theorem clause584 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause530 P h v0 v2 hp v3 v4 v5
  · exact clause374 P h v0 v1 v2 hp v3 v4

private theorem clause585 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause536 P h v0 v2 hp v3 v4 v5
  · exact clause372 P h v0 v1 hp v3 v4

private theorem clause586 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause539 P h v0 v2 hp v3 v4 v5
  · exact clause368 P h v0 v1 v2 hp v3 v4

private theorem clause587 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause543 P h v0 v2 hp v3 v4 v5
  · exact clause372 P h v0 v1 hp v3 v4

private theorem clause588 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause543 P h v0 v2 hp v3 v4 v5
  · exact clause552 P h v0 v1 v2 hp v3 v4 v5

private theorem clause589 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = true) (v2 : P.lt 5 0 3 = true) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = false) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause548 P h v0 v1 v3 hp v4 v5 v6
  · exact clause373 P h v2 hp v4 v5

private theorem clause590 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 5 0 3 = false) (v3 : P.lt 5 3 7 = false) (v4 : P.lt 7 3 5 = true) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 4
  · exact clause555 P h v0 v1 v3 hp v4 v5 v6
  · exact clause367 P h v2 v3 hp v4 v5

private theorem clause591 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause479 P h v0 hp v1 v3 v4 v5
  · exact clause558 P h v0 hp v1 v2 v3 v4 v5

private theorem clause592 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause482 P h v0 hp v1 v2 v3 v4 v5
  · exact clause579 P h v0 hp v1 v2 v3 v4

private theorem clause593 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause483 P h v0 hp v1 v2 v3 v4 v5
  · exact clause582 P h v0 hp v2 v3 v4 v5

private theorem clause594 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause485 P h v0 hp v1 v3 v4 v5
  · exact clause589 P h v0 hp v1 v2 v3 v4 v5

private theorem clause595 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause487 P h v0 hp v1 v2 v3 v4 v5
  · exact clause565 P h v0 hp v1 v2 v3 v4 v5

private theorem clause596 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v4
  · exact clause465 P h v0 hp v1 v2 v3 v4

private theorem clause597 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 0 3 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v4
  · exact clause467 P h hp v0 v1 v2 v3 v4

private theorem clause598 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v5
  · exact clause469 P h v0 hp v1 v2 v3 v4 v5

private theorem clause599 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v4
  · exact clause471 P h v0 hp v1 v2 v3 v4

private theorem clause600 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v5
  · exact clause473 P h v0 hp v1 v2 v3 v4 v5

private theorem clause601 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v3
  · exact clause495 P h v0 hp v1 v2 v3

private theorem clause602 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v3
  · exact clause532 P h v0 hp v1 v2 v3

private theorem clause603 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v3
  · exact clause533 P h v0 hp v1 v2 v3

private theorem clause604 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v4
  · exact clause540 P h v0 hp v1 v2 v3 v4

private theorem clause605 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v4
  · exact clause541 P h v0 hp v1 v2 v3 v4

private theorem clause606 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v4
  · exact clause556 P h v0 hp v1 v2 v3 v4

private theorem clause607 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v4
  · exact clause568 P h v0 hp v1 v2 v3 v4

private theorem clause608 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v5
  · exact clause578 P h v0 hp v1 v2 v3 v4

private theorem clause609 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause494 P h hp v5
  · exact clause579 P h v0 hp v1 v2 v3 v4

private theorem clause610 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause517 P h v0 hp v1 v2 v4 v5
  · exact clause477 P h hp v1 v3 v4 v5

private theorem clause611 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause517 P h v0 hp v1 v2 v4 v5
  · exact clause480 P h hp v1 v2 v3 v4 v5

private theorem clause612 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause518 P h v0 hp v1 v2 v5
  · exact clause489 P h hp v1 v2 v3 v4 v5

private theorem clause613 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause519 P h v0 hp v1 v2 v5
  · exact clause489 P h hp v1 v2 v3 v4 v5

private theorem clause614 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause519 P h v0 hp v1 v2 v5
  · exact clause578 P h v0 hp v1 v2 v3 v4

private theorem clause615 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause522 P h v0 hp v2 v3 v4 v5
  · exact clause477 P h hp v1 v3 v4 v5

private theorem clause616 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause557 P h v0 hp v1 v2 v3 v4 v5
  · exact clause478 P h v0 hp v1 v3 v4 v5

private theorem clause617 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause559 P h v0 hp v1 v2 v3 v4 v5
  · exact clause484 P h v0 hp v1 v2 v3 v4 v5

private theorem clause618 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause564 P h v0 hp v1 v2 v3 v4 v5
  · exact clause488 P h v0 hp v1 v2 v3 v4 v5

private theorem clause619 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause570 P h v0 hp v1 v2 v3 v4 v5
  · exact clause477 P h hp v1 v3 v4 v5

private theorem clause620 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = true) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause571 P h v0 hp v1 v2 v3 v4 v5
  · exact clause581 P h v0 hp v2 v3 v4 v5

private theorem clause621 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause572 P h v0 hp v1 v2 v3 v4 v5
  · exact clause480 P h hp v1 v2 v3 v4 v5

private theorem clause622 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 0 3 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause583 P h v0 hp v1 v2 v3 v4 v5
  · exact clause486 P h v0 hp v1 v3 v4 v5

private theorem clause623 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = false) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause588 P h v0 hp v2 v3 v4 v5
  · exact clause477 P h hp v1 v3 v4 v5

private theorem clause624 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 0 3 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 7 3 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause590 P h v0 hp v1 v2 v3 v4 v5
  · exact clause481 P h v0 hp v1 v2 v3 v4 v5

private theorem clause625 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause566 P h v0 hp v1 v2 v3 v4
  · exact clause601 P h v0 hp v3 v4

private theorem clause626 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause567 P h v0 hp v1 v2 v3 v4
  · exact clause575 P h v0 hp v1 v2 v3 v4

private theorem clause627 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause586 P h v0 hp v1 v2 v3 v4
  · exact clause613 P h v0 hp v1 v2 v3 v4

private theorem clause628 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause591 P h v0 hp v1 v2 v3 v4
  · exact clause622 P h v0 hp v1 v2 v3 v4

private theorem clause629 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause592 P h v0 hp v1 v2 v3 v4
  · exact clause618 P h v0 hp v1 v2 v3 v4

private theorem clause630 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause593 P h v0 hp v1 v2 v3 v4
  · exact clause580 P h v0 hp v1 v2 v3

private theorem clause631 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause596 P h v0 hp v2 v3 v4
  · exact clause576 P h v0 hp v1 v2 v3 v4

private theorem clause632 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause597 P h hp v1 v2 v3 v4
  · exact clause601 P h v0 hp v3 v4

private theorem clause633 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause598 P h v0 hp v1 v2 v3 v4
  · exact clause608 P h v0 hp v1 v2 v3 v4

private theorem clause634 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause606 P h v0 hp v1 v2 v3
  · exact clause599 P h v0 hp v1 v2 v3

private theorem clause635 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 7 3 5 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause607 P h v0 hp v1 v2 v3
  · exact clause601 P h v0 hp v2 v3

private theorem clause636 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause609 P h v0 hp v1 v2 v3 v4
  · exact clause600 P h v0 hp v1 v2 v3 v4

private theorem clause637 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause610 P h v0 hp v1 v2 v3 v4
  · exact clause561 P h v0 hp v1 v2 v3 v4

private theorem clause638 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause611 P h v0 hp v1 v2 v3 v4
  · exact clause584 P h v0 hp v1 v2 v3 v4

private theorem clause639 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause615 P h v0 hp v1 v2 v3 v4
  · exact clause562 P h v0 hp v1 v2 v3 v4

private theorem clause640 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause616 P h v0 hp v1 v2 v3 v4
  · exact clause594 P h v0 hp v1 v2 v3 v4

private theorem clause641 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause617 P h v0 hp v1 v2 v3 v4
  · exact clause614 P h v0 hp v1 v2 v3 v4

private theorem clause642 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause619 P h v0 hp v1 v2 v3 v4
  · exact clause585 P h v0 hp v1 v2 v3 v4

private theorem clause643 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause620 P h v0 hp v1 v2 v3 v4
  · exact clause612 P h v0 hp v1 v2 v3 v4

private theorem clause644 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause621 P h v0 hp v1 v2 v3 v4
  · exact clause563 P h v0 hp v1 v2 v3 v4

private theorem clause645 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause623 P h v0 hp v1 v2 v3 v4
  · exact clause587 P h v0 hp v1 v2 v3 v4

private theorem clause646 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 3 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 0 3
  · exact clause624 P h v0 hp v1 v2 v3 v4
  · exact clause595 P h v0 hp v1 v2 v3 v4

private theorem clause647 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause538 P h v1 hp v2 v3
  · exact clause630 P h v0 v1 hp v2 v3

private theorem clause648 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause538 P h v1 hp v2 v3
  · exact clause641 P h v0 v1 hp v2 v3

private theorem clause649 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause626 P h v0 v1 hp v2 v3
  · exact clause604 P h v0 v1 hp v2 v3

private theorem clause650 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause628 P h v0 v1 hp v2 v3
  · exact clause629 P h v0 v1 hp v2 v3

private theorem clause651 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause631 P h v0 v1 hp v2 v3
  · exact clause605 P h v0 v1 hp v2 v3

private theorem clause652 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause634 P h v0 hp v2 v3
  · exact clause633 P h v0 v1 hp v2 v3

private theorem clause653 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause634 P h v0 hp v2 v3
  · exact clause636 P h v0 v1 hp v2 v3

private theorem clause654 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause635 P h v0 hp v2 v3
  · exact clause625 P h v0 v1 hp v2 v3

private theorem clause655 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause635 P h v0 hp v2 v3
  · exact clause632 P h v0 v1 hp v2 v3

private theorem clause656 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause637 P h v0 v1 hp v2 v3
  · exact clause638 P h v0 v1 hp v2 v3

private theorem clause657 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause639 P h v0 v1 hp v2 v3
  · exact clause627 P h v0 v1 hp v2 v3

private theorem clause658 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause640 P h v0 v1 hp v2 v3
  · exact clause646 P h v0 v1 hp v2 v3

private theorem clause659 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause642 P h v0 v1 hp v2 v3
  · exact clause643 P h v0 v1 hp v2 v3

private theorem clause660 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 3 5 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 7 3 5
  · exact clause645 P h v0 v1 hp v2 v3
  · exact clause644 P h v0 v1 hp v2 v3

private theorem clause661 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause602 P h hp v0 v1 v2
  · exact clause655 P h hp v0 v1 v2

private theorem clause662 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause603 P h hp v0 v1 v2
  · exact clause653 P h hp v0 v1 v2

private theorem clause663 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause647 P h hp v0 v1 v2
  · exact clause648 P h hp v0 v1 v2

private theorem clause664 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause649 P h hp v0 v1 v2
  · exact clause654 P h hp v0 v1 v2

private theorem clause665 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause651 P h hp v0 v1 v2
  · exact clause652 P h hp v0 v1 v2

private theorem clause666 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause658 P h hp v0 v1 v2
  · exact clause650 P h hp v0 v1 v2

private theorem clause667 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause659 P h hp v0 v1 v2
  · exact clause657 P h hp v0 v1 v2

private theorem clause668 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause660 P h hp v0 v1 v2
  · exact clause656 P h hp v0 v1 v2

private theorem clause669 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 3 5 = -1) (v1 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause661 P h hp v0 v1
  · exact clause664 P h hp v0 v1

private theorem clause670 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 3 5 = 1) (v1 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause662 P h hp v0 v1
  · exact clause665 P h hp v0 v1

private theorem clause671 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 3 5 = 1) (v1 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause666 P h hp v0 v1
  · exact clause663 P h hp v0 v1

private theorem clause672 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 3 5 = -1) (v1 : P.sgn 3 6 = -1) : False := by
  cases hp : P.lt 5 3 7
  · exact clause668 P h hp v0 v1
  · exact clause667 P h hp v0 v1

private theorem clause673 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 3 6 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause670 P h hp v0
  · exact clause669 P h hp v0

private theorem clause674 (P : Pattern sevenVertex5) (h : Satisfies P) (v0 : P.sgn 3 6 = -1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause671 P h hp v0
  · exact clause672 P h hp v0

private theorem clause675 (P : Pattern sevenVertex5) (h : Satisfies P)  : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause673 P h hp
  · exact clause674 P h hp

theorem seven_vertex_case_5 (P : Pattern sevenVertex5) : ¬ Satisfies P := by
  intro h
  exact clause675 P h
theorem seven_vertex_entry_5 : (instances 7)[5]? =
    some ("theta_1_2_5_rot1", sevenVertex5) := rfl

end Thrackle

#print axioms Thrackle.seven_vertex_case_5
#print axioms Thrackle.seven_vertex_entry_5
