import SevenVertexSupport
namespace Thrackle
def eightVertex6 : Inst := ⟨8, #[(0, 1), (0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 1)], [(0, [0, 1, 3]), (1, [0, 2, 8])]⟩
open SevenVertexSupport

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have h251 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h251
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause5 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have h251 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := h251
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause6 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) : False := by
  have h252 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause7 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = 1) : False := by
  have h252 := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have equation := h252
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause8 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 8 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.lt 0 6 7 = false) : False := by
  have h262 := k2Parity P 0 6 7 6 7 7 8 <|
    h.k2 0 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h262
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause9 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 8 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.lt 0 6 7 = false) : False := by
  have h262 := k2Parity P 0 6 7 6 7 7 8 <|
    h.k2 0 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h262
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause10 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 2 3 = 1) : False := by
  have h289 := h.k1 2 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 2 3 (by decide)
  have equation := h289
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0] at equation

private theorem clause11 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  have h290 := k2Parity P 2 0 3 0 1 3 4 <|
    h.k2 2 (by decide) 0 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h290
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause12 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 2 3 = -1) (v3 : P.sgn 2 4 = -1) : False := by
  have h290 := k2Parity P 2 0 3 0 1 3 4 <|
    h.k2 2 (by decide) 0 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 3 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have equation := h290
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause13 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause14 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause15 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause16 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause17 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause18 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause19 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause20 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause21 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause22 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause23 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause24 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
  have h291 := k2Parity P 2 0 4 0 1 4 5 <|
    h.k2 2 (by decide) 0 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 5 (by decide)
  have equation := h291
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause25 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause26 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause27 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause28 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause29 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause30 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause31 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause32 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause33 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause34 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause35 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause36 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h292 := k2Parity P 2 0 5 0 1 5 6 <|
    h.k2 2 (by decide) 0 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 5 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h292
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause37 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h293 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h293
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause38 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h293 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h293
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause39 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = 1) : False := by
  have h293 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h293
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause40 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  have h293 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h293
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause41 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 2 7 = -1) : False := by
  have h293 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h293
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause42 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 6 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = -1) : False := by
  have h293 := k2Parity P 2 0 6 0 1 6 7 <|
    h.k2 2 (by decide) 0 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have equation := h293
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause43 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  have h294 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h294
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause44 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 2 7 = -1) : False := by
  have h294 := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h294
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2] at equation

private theorem clause45 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have h295 := k2Parity P 2 0 3 0 3 3 4 <|
    h.k2 2 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h295
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause46 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have h300 := k2Parity P 2 0 3 1 3 3 4 <|
    h.k2 2 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := h300
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause47 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 2 8 = false) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 6 7 = false) : False := by
  have h314 := k2Parity P 2 6 7 6 7 7 8 <|
    h.k2 2 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h314
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause48 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 2 8 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 6 7 = false) : False := by
  have h314 := k2Parity P 2 6 7 6 7 7 8 <|
    h.k2 2 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h314
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause49 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 2 8 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 2 6 7 = true) : False := by
  have h314 := k2Parity P 2 6 7 6 7 7 8 <|
    h.k2 2 (by decide) 6 7 6 7 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h314
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause50 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 6 8 = -1) (v2 : P.sgn 2 6 = -1) (v3 : P.lt 6 0 2 = false) : False := by
  have h424 := h.k1 6 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 6 8 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h424
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause51 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 6 8 = 1) (v2 : P.lt 6 0 8 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 2 8 = false) : False := by
  have h424 := h.k1 6 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 6 8 (by decide)
  have rev2 := P.not_lt 6 0 8 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have equation := h424
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause52 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 6 8 = 1) (v2 : P.lt 6 0 8 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.lt 6 0 2 = false) : False := by
  have h424 := h.k1 6 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 6 8 (by decide)
  have rev2 := P.not_lt 6 0 8 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h424
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause53 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 6 8 = -1) (v2 : P.lt 6 0 8 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.lt 6 0 2 = true) : False := by
  have h424 := h.k1 6 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 6 8 (by decide)
  have rev2 := P.not_lt 6 0 8 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h424
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause54 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 6 8 = -1) (v2 : P.lt 6 0 8 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.lt 6 0 2 = true) (v5 : P.lt 6 2 8 = true) : False := by
  have h424 := h.k1 6 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 6 8 (by decide)
  have rev2 := P.not_lt 6 0 8 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 6 2 8 (by decide) (by decide) (by decide)
  have equation := h424
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause55 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 6 8 = 1) (v2 : P.sgn 2 6 = 1) (v3 : P.lt 6 0 2 = true) : False := by
  have h424 := h.k1 6 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 6 8 (by decide)
  have rev2 := P.sgn_anti 2 6 (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h424
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause56 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 1 6 = -1) (v2 : P.lt 6 0 1 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.lt 6 0 2 = false) : False := by
  have h425 := k2Parity P 6 0 1 0 1 0 2 <|
    h.k2 6 (by decide) 0 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 1 6 (by decide)
  have rev2 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h425
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause57 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 1 6 = 1) (v2 : P.lt 6 0 1 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.lt 6 0 2 = false) (v5 : P.lt 6 1 2 = true) : False := by
  have h425 := k2Parity P 6 0 1 0 1 0 2 <|
    h.k2 6 (by decide) 0 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 1 6 (by decide)
  have rev2 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h425
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause58 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.lt 6 0 2 = true) (v5 : P.sgn 6 8 = -1) : False := by
  have h449 := k2Parity P 6 1 7 0 2 7 8 <|
    h.k2 6 (by decide) 1 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.sgn_anti 2 6 (by decide)
  have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 6 8 (by decide)
  have equation := h449
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause59 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 6 8 = 1) (v3 : P.lt 6 0 8 = false) : False := by
  have h453 := k2Parity P 6 1 7 0 8 7 8 <|
    h.k2 6 (by decide) 1 7 0 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 6 8 (by decide)
  have rev3 := P.not_lt 6 0 8 (by decide) (by decide) (by decide)
  have equation := h453
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause60 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 6 8 = -1) (v3 : P.lt 6 0 8 = true) : False := by
  have h453 := k2Parity P 6 1 7 0 8 7 8 <|
    h.k2 6 (by decide) 1 7 0 8 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 6 8 (by decide)
  have rev3 := P.not_lt 6 0 8 (by decide) (by decide) (by decide)
  have equation := h453
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause61 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.lt 7 0 2 = false) : False := by
  have h465 := h.k1 7 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h465
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause62 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = 1) : False := by
  have h465 := h.k1 7 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have equation := h465
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1] at equation

private theorem clause63 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = true) : False := by
  have h465 := h.k1 7 (by decide) 1 0 2 8 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := h465
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex6,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause64 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause57 P h v3 hp v0 v4 v2 v1
  · exact clause56 P h v3 hp v0 v4 v2

private theorem clause65 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 6 2 8 = false) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause47 P h v2 v4 v5 hp
  · exact clause58 P h v0 hp v3 v4 v1 v6

private theorem clause66 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 2 8 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause48 P h v0 v1 v2 hp
  · exact clause49 P h v0 v1 v2 hp

private theorem clause67 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 0 8 = false) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause51 P h v2 v5 v1 v3 v0 hp
  · exact clause66 P h hp v3 v4

private theorem clause68 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 6 0 8 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 2 8
  · exact clause65 P h v0 v1 hp v3 v4 v5 v6
  · exact clause54 P h v3 v6 v2 v4 v1 hp

private theorem clause69 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause10 P h hp
  · exact clause11 P h v1 v0 hp v2

private theorem clause70 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause10 P h hp
  · exact clause12 P h v1 v0 hp v2

private theorem clause71 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause10 P h hp
  · exact clause45 P h v0 hp v1

private theorem clause72 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 3 (by decide) with hp | hp
  · exact clause10 P h hp
  · exact clause46 P h v0 hp v1

private theorem clause73 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 8 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause8 P h v0 v1 v2 hp
  · exact clause59 P h hp v1 v3 v0

private theorem clause74 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 8 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause9 P h v0 v1 v2 hp
  · exact clause60 P h hp v1 v3 v0

private theorem clause75 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 0 8 = true) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause68 P h hp v0 v1 v2 v3 v4 v5
  · exact clause60 P h hp v2 v5 v1

private theorem clause76 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause1 P h hp v0 v1
  · exact clause4 P h hp v2 v1 v3 v4 v5

private theorem clause77 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause1 P h hp v0 v1
  · exact clause5 P h hp v2 v1 v3 v4 v5

private theorem clause78 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause64 P h hp v0 v1 v2 v3
  · exact clause0 P h hp v0 v1

private theorem clause79 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause3 P h hp v0 v1
  · exact clause7 P h hp v1 v2

private theorem clause80 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause3 P h hp v2 v3
  · exact clause77 P h v0 v1 hp v3 v4 v5

private theorem clause81 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause6 P h hp v1 v2
  · exact clause2 P h hp v0 v1

private theorem clause82 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 0 7 = 1) : False := by
  cases hp : P.lt 7 0 1
  · exact clause6 P h hp v2 v4
  · exact clause76 P h v0 v1 hp v2 v3 v4

private theorem clause83 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 0 8
  · exact clause53 P h v1 v4 hp v3 v0
  · exact clause74 P h hp v1 v2 v4

private theorem clause84 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 6 8 = -1) : False := by
  cases hp : P.lt 6 0 8
  · exact clause53 P h v1 v4 hp v2 v0
  · exact clause75 P h v0 hp v1 v2 v3 v4

private theorem clause85 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 0 8
  · exact clause67 P h v0 hp v1 v2 v3 v4
  · exact clause52 P h v1 v4 hp v2 v0

private theorem clause86 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 6 8 = 1) : False := by
  cases hp : P.lt 6 0 8
  · exact clause73 P h hp v1 v2 v4
  · exact clause52 P h v1 v4 hp v3 v0

private theorem clause87 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause85 P h v0 v1 v2 v3 hp
  · exact clause50 P h v1 hp v2 v0

private theorem clause88 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause86 P h v0 v1 v2 v3 hp
  · exact clause50 P h v1 hp v3 v0

private theorem clause89 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause55 P h v1 hp v3 v0
  · exact clause83 P h v0 v1 v2 v3 hp

private theorem clause90 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 6 8 (by decide) with hp | hp
  · exact clause55 P h v1 hp v2 v0
  · exact clause84 P h v0 v1 v2 v3 hp

private theorem clause91 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause89 P h v1 hp v4 v5
  · exact clause80 P h v0 v1 v2 v3 hp v4

private theorem clause92 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause90 P h v1 hp v4 v5
  · exact clause82 P h v0 v1 v2 hp v3

private theorem clause93 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause78 P h v0 v1 hp v2
  · exact clause87 P h v1 hp v2 v3

private theorem clause94 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause78 P h v0 v1 hp v3
  · exact clause88 P h v1 hp v2 v3

private theorem clause95 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause81 P h v0 v1 hp
  · exact clause61 P h hp v2 v1

private theorem clause96 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause63 P h hp v1 v0
  · exact clause62 P h hp v1

private theorem clause97 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause81 P h v0 v1 hp
  · exact clause62 P h hp v2

private theorem clause98 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause92 P h v0 v1 v2 hp v3 v4
  · exact clause62 P h hp v4

private theorem clause99 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause79 P h v2 v3 hp
  · exact clause91 P h v0 v1 v2 v3 hp v4

private theorem clause100 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause79 P h v2 v3 hp
  · exact clause94 P h v0 v1 hp v4

private theorem clause102 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause37 P h v1 v2 v0 hp v3 v4
  · exact clause97 P h hp v2 v4

private theorem clause103 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause38 P h v1 v2 v0 hp v3 v4
  · exact clause44 P h v2 hp v4

private theorem clause104 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause39 P h v1 v2 v0 hp v3 v4
  · exact clause97 P h hp v2 v4

private theorem clause105 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause40 P h v1 v2 v0 hp v3 v4
  · exact clause97 P h hp v2 v4

private theorem clause106 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause41 P h v1 v2 v0 hp v3 v4
  · exact clause44 P h v2 hp v4

private theorem clause107 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause42 P h v1 v2 v0 hp v3 v4
  · exact clause44 P h v2 hp v4

private theorem clause108 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause43 P h v0 hp v1
  · exact clause95 P h hp v0 v1

private theorem clause109 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause99 P h v0 v1 hp v2 v3
  · exact clause44 P h v2 hp v4

private theorem clause110 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 1 2
  · exact clause100 P h v0 v1 hp v2 v3
  · exact clause44 P h v2 hp v4

private theorem clause111 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause98 P h v0 v1 hp v2 v3
  · exact clause96 P h hp v3

private theorem clause112 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause102 P h v0 v1 hp v2 v3
  · exact clause96 P h hp v3

private theorem clause113 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause104 P h v0 v1 hp v2 v3
  · exact clause96 P h hp v3

private theorem clause114 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause105 P h v0 v1 hp v2 v3
  · exact clause96 P h hp v3

private theorem clause115 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause108 P h hp v3
  · exact clause103 P h v0 v1 hp v2 v3

private theorem clause116 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause108 P h hp v3
  · exact clause106 P h v0 v1 hp v2 v3

private theorem clause117 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause108 P h hp v3
  · exact clause107 P h v0 v1 hp v2 v3

private theorem clause118 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause108 P h hp v3
  · exact clause109 P h v0 v1 hp v2 v3

private theorem clause119 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 2 7 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause108 P h hp v3
  · exact clause110 P h v0 v1 hp v2 v3

private theorem clause120 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause112 P h v0 v1 v2 hp
  · exact clause115 P h v0 v1 v2 hp

private theorem clause121 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause113 P h v0 v1 v2 hp
  · exact clause116 P h v0 v1 v2 hp

private theorem clause122 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause114 P h v0 v1 v2 hp
  · exact clause117 P h v0 v1 v2 hp

private theorem clause123 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause111 P h v0 v1 v2 hp
  · exact clause118 P h v0 v1 v2 hp

private theorem clause124 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause93 P h v0 v1 v2 hp
  · exact clause119 P h v0 v1 v2 hp

private theorem clause125 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause13 P h v0 v2 hp v1 v3 v4
  · exact clause72 P h hp v3

private theorem clause126 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause14 P h v0 v2 hp v1 v3 v4
  · exact clause72 P h hp v3

private theorem clause127 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause17 P h v0 v2 hp v1 v3 v4
  · exact clause72 P h hp v3

private theorem clause128 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause18 P h v0 v2 hp v1 v3 v4
  · exact clause72 P h hp v3

private theorem clause129 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause21 P h v0 v2 hp v1 v3 v4
  · exact clause70 P h hp v0 v3

private theorem clause130 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause22 P h v0 v2 hp v1 v3 v4
  · exact clause70 P h hp v0 v3

private theorem clause131 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause23 P h v0 v2 hp v1 v3 v4
  · exact clause70 P h hp v0 v3

private theorem clause132 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause24 P h v0 v2 hp v1 v3 v4
  · exact clause70 P h hp v0 v3

private theorem clause133 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause69 P h hp v0 v3
  · exact clause15 P h v0 v2 hp v1 v3 v4

private theorem clause134 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause69 P h hp v0 v3
  · exact clause16 P h v0 v2 hp v1 v3 v4

private theorem clause135 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause69 P h hp v0 v3
  · exact clause19 P h v0 v2 hp v1 v3 v4

private theorem clause136 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 1 2
  · exact clause69 P h hp v0 v3
  · exact clause20 P h v0 v2 hp v1 v3 v4

private theorem clause137 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause125 P h hp v0 v1 v2 v3
  · exact clause71 P h hp v2

private theorem clause138 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause126 P h hp v0 v1 v2 v3
  · exact clause71 P h hp v2

private theorem clause139 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause127 P h hp v0 v1 v2 v3
  · exact clause71 P h hp v2

private theorem clause140 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause128 P h hp v0 v1 v2 v3
  · exact clause71 P h hp v2

private theorem clause141 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause133 P h hp v0 v1 v2 v3
  · exact clause129 P h hp v0 v1 v2 v3

private theorem clause142 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause134 P h hp v0 v1 v2 v3
  · exact clause130 P h hp v0 v1 v2 v3

private theorem clause143 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause135 P h hp v0 v1 v2 v3
  · exact clause131 P h hp v0 v1 v2 v3

private theorem clause144 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause136 P h hp v0 v1 v2 v3
  · exact clause132 P h hp v0 v1 v2 v3

private theorem clause145 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause137 P h v0 v1 hp v2
  · exact clause141 P h v0 v1 hp v2

private theorem clause146 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause138 P h v0 v1 hp v2
  · exact clause142 P h v0 v1 hp v2

private theorem clause147 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause139 P h v0 v1 hp v2
  · exact clause143 P h v0 v1 hp v2

private theorem clause148 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause140 P h v0 v1 hp v2
  · exact clause144 P h v0 v1 hp v2

private theorem clause149 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause25 P h v0 v2 hp v1 v3 v4
  · exact clause146 P h hp v0 v3

private theorem clause150 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause26 P h v0 v2 hp v1 v3 v4
  · exact clause146 P h hp v0 v3

private theorem clause151 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause29 P h v0 v2 hp v1 v3 v4
  · exact clause146 P h hp v0 v3

private theorem clause152 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause31 P h v0 v2 hp v1 v3 v4
  · exact clause148 P h hp v0 v3

private theorem clause153 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause32 P h v0 v2 hp v1 v3 v4
  · exact clause148 P h hp v0 v3

private theorem clause154 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause35 P h v0 v2 hp v1 v3 v4
  · exact clause148 P h hp v0 v3

private theorem clause155 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause145 P h hp v0 v3
  · exact clause27 P h v0 v2 hp v1 v3 v4

private theorem clause156 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause145 P h hp v0 v3
  · exact clause28 P h v0 v2 hp v1 v3 v4

private theorem clause157 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause145 P h hp v0 v3
  · exact clause30 P h v0 v2 hp v1 v3 v4

private theorem clause158 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause147 P h hp v0 v3
  · exact clause33 P h v0 v2 hp v1 v3 v4

private theorem clause159 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause147 P h hp v0 v3
  · exact clause34 P h v0 v2 hp v1 v3 v4

private theorem clause160 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 1 2
  · exact clause147 P h hp v0 v3
  · exact clause36 P h v0 v2 hp v1 v3 v4

private theorem clause161 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause149 P h hp v0 v1 v2 v3
  · exact clause158 P h hp v0 v1 v2 v3

private theorem clause162 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause150 P h hp v0 v1 v2 v3
  · exact clause159 P h hp v0 v1 v2 v3

private theorem clause163 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause151 P h hp v0 v1 v2 v3
  · exact clause160 P h hp v0 v1 v2 v3

private theorem clause164 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause155 P h hp v0 v1 v2 v3
  · exact clause152 P h hp v0 v1 v2 v3

private theorem clause165 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause156 P h hp v0 v1 v2 v3
  · exact clause153 P h hp v0 v1 v2 v3

private theorem clause166 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 5 0 2
  · exact clause157 P h hp v0 v1 v2 v3
  · exact clause154 P h hp v0 v1 v2 v3

private theorem clause167 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause164 P h v0 v1 hp v2
  · exact clause161 P h v0 v1 hp v2

private theorem clause168 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause165 P h v0 v1 hp v2
  · exact clause162 P h v0 v1 hp v2

private theorem clause169 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 2 5 (by decide) with hp | hp
  · exact clause166 P h v0 v1 hp v2
  · exact clause163 P h v0 v1 hp v2

private theorem clause170 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause120 P h hp v0 v1
  · exact clause168 P h hp v0 v1

private theorem clause171 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause121 P h hp v0 v1
  · exact clause169 P h hp v0 v1

private theorem clause172 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause123 P h hp v0 v1
  · exact clause122 P h hp v0 v1

private theorem clause173 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause167 P h hp v0 v1
  · exact clause124 P h hp v0 v1

private theorem clause174 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause170 P h hp v0
  · exact clause172 P h hp v0

private theorem clause175 (P : Pattern eightVertex6) (h : Satisfies P) (v0 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause173 P h hp v0
  · exact clause171 P h hp v0

private theorem clause176 (P : Pattern eightVertex6) (h : Satisfies P)  : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause174 P h hp
  · exact clause175 P h hp

theorem eight_vertex_case_6 (P : Pattern eightVertex6) : ¬ Satisfies P := by
  intro h
  exact clause176 P h
theorem eight_vertex_entry_6 : (instances 8)[6]? =
    some ("theta_1_2_6_rot0", eightVertex6) := rfl

end Thrackle

#print axioms Thrackle.eight_vertex_case_6
#print axioms Thrackle.eight_vertex_entry_6
