import SevenVertexSupport
namespace Thrackle
def eightVertex3 : Inst := ⟨8, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 5)], [(0, [0, 2, 3]), (5, [5, 8, 6])]⟩
open SevenVertexSupport

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause1 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause2 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause3 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause4 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause5 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause6 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause7 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause8 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause9 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause10 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause11 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause12 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause13 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause14 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause15 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause16 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause17 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause18 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause19 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause20 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause21 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause22 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause23 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause24 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause25 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause26 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause27 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause28 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause29 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause30 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause31 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause32 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause33 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause34 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause35 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause36 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause37 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause38 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause39 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause40 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause41 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause42 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause43 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause44 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = false) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause45 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 0 2 = true) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause46 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause47 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h431 := k2Parity P 6 0 7 0 2 7 8 <|
    h.k2 6 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h431
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause48 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause49 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause50 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause51 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause52 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause53 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause54 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause55 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause56 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause57 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause58 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause59 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause60 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause61 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause62 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause63 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause64 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause65 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause66 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause67 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause68 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause69 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause70 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause71 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause72 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause73 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause74 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause75 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause76 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause77 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause78 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause79 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause80 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause81 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause82 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause83 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause84 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause85 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause86 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause87 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause88 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause89 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause90 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause91 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause92 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = false) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause93 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.lt 6 0 1 = true) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have rev6 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause94 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause95 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) : False := by
  have h445 := k2Parity P 6 1 7 0 1 7 8 <|
    h.k2 6 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 1 6 (by decide)
  have equation := h445
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause96 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause97 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause98 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause99 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause100 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause101 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause102 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause103 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause104 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause105 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause106 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause107 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause108 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause109 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause110 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause111 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause112 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause113 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause114 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause115 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause116 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause117 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause118 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause119 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause120 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause121 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause122 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause123 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause124 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause125 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause126 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause127 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause128 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause129 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause130 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause131 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause132 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause133 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause134 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause135 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause136 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause137 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause138 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause139 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause140 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = false) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause141 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 6 1 2 = true) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause142 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause143 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  have h448 := k2Parity P 6 2 7 1 2 7 8 <|
    h.k2 6 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 6 8 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 6 8 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h448
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, eightVertex3,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause144 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause50 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause51 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause145 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause52 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause53 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause146 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause54 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause55 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause147 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause56 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause57 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause148 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause60 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause61 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause149 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause62 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause63 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause150 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause68 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause69 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause151 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause70 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause71 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause152 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause72 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause73 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause153 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause74 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause75 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause154 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause80 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause81 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause155 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause82 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause83 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause156 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause86 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause87 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause157 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = false) (v3 : P.lt 1 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause88 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause89 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause158 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause90 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause91 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause159 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 1 6 7 = true) (v3 : P.lt 1 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause92 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause93 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause160 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause98 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause99 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause161 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause100 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause101 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause162 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause102 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause103 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause163 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause104 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause105 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause164 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause108 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause109 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause165 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause110 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause111 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause166 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause116 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause117 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause167 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause118 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause119 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause168 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause120 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause121 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause169 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause122 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause123 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause170 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause128 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause129 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause171 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause130 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause131 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause172 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause134 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause135 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause173 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause136 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause137 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause174 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause138 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause139 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause175 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 1 2
  · exact clause140 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause141 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause176 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause2 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause3 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause177 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause4 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause5 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause178 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause6 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause7 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause179 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause8 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause9 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause180 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause12 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause13 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause181 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause14 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause15 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause182 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause20 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause21 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause183 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause22 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause23 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause184 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause24 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause25 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause185 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause26 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause27 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause186 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause32 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause33 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause187 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause34 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause35 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause188 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause38 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause39 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause189 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause40 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause41 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause190 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause42 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause43 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause191 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 0 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 6 0 2
  · exact clause44 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause45 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause192 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause0 P h hp v0 v3 v4 v5 v7
  · exact clause76 P h hp v0 v1 v2 v5 v6

private theorem clause193 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause0 P h hp v0 v3 v4 v5 v7
  · exact clause78 P h hp v0 v1 v2 v5 v6

private theorem clause194 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause0 P h hp v0 v3 v4 v5 v7
  · exact clause152 P h hp v0 v1 v2 v5 v6

private theorem clause195 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause0 P h hp v0 v3 v4 v5 v7
  · exact clause154 P h hp v0 v1 v2 v5 v6

private theorem clause196 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause1 P h hp v0 v3 v4 v5 v7
  · exact clause77 P h hp v0 v1 v2 v5 v6

private theorem clause197 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause1 P h hp v0 v3 v4 v5 v7
  · exact clause79 P h hp v0 v1 v2 v5 v6

private theorem clause198 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause1 P h hp v0 v3 v4 v5 v7
  · exact clause153 P h hp v0 v1 v2 v5 v6

private theorem clause199 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause1 P h hp v0 v3 v4 v5 v7
  · exact clause155 P h hp v0 v1 v2 v5 v6

private theorem clause200 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause10 P h hp v0 v3 v4 v5 v7
  · exact clause76 P h hp v0 v1 v2 v5 v6

private theorem clause201 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause10 P h hp v0 v3 v4 v5 v7
  · exact clause78 P h hp v0 v1 v2 v5 v6

private theorem clause202 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause10 P h hp v0 v3 v4 v5 v7
  · exact clause152 P h hp v0 v1 v2 v5 v6

private theorem clause203 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause10 P h hp v0 v3 v4 v5 v7
  · exact clause154 P h hp v0 v1 v2 v5 v6

private theorem clause204 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause11 P h hp v0 v3 v4 v5 v7
  · exact clause77 P h hp v0 v1 v2 v5 v6

private theorem clause205 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause11 P h hp v0 v3 v4 v5 v7
  · exact clause79 P h hp v0 v1 v2 v5 v6

private theorem clause206 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause11 P h hp v0 v3 v4 v5 v7
  · exact clause153 P h hp v0 v1 v2 v5 v6

private theorem clause207 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause11 P h hp v0 v3 v4 v5 v7
  · exact clause155 P h hp v0 v1 v2 v5 v6

private theorem clause208 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause16 P h hp v0 v3 v4 v5 v7
  · exact clause84 P h hp v0 v1 v2 v5 v6

private theorem clause209 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause16 P h hp v0 v3 v4 v5 v7
  · exact clause94 P h hp v0 v1 v2 v5 v6

private theorem clause210 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause16 P h hp v0 v3 v4 v5 v7
  · exact clause156 P h hp v0 v1 v2 v5 v6

private theorem clause211 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause16 P h hp v0 v3 v4 v5 v7
  · exact clause158 P h hp v0 v1 v2 v5 v6

private theorem clause212 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause17 P h hp v0 v3 v4 v5 v7
  · exact clause85 P h hp v0 v1 v2 v5 v6

private theorem clause213 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause17 P h hp v0 v3 v4 v5 v7
  · exact clause95 P h hp v0 v1 v2 v5 v6

private theorem clause214 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause17 P h hp v0 v3 v4 v5 v7
  · exact clause157 P h hp v0 v1 v2 v5 v6

private theorem clause215 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause17 P h hp v0 v3 v4 v5 v7
  · exact clause159 P h hp v0 v1 v2 v5 v6

private theorem clause216 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause18 P h hp v0 v3 v4 v5 v7
  · exact clause84 P h hp v0 v1 v2 v5 v6

private theorem clause217 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause18 P h hp v0 v3 v4 v5 v7
  · exact clause94 P h hp v0 v1 v2 v5 v6

private theorem clause218 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause18 P h hp v0 v3 v4 v5 v7
  · exact clause156 P h hp v0 v1 v2 v5 v6

private theorem clause219 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause18 P h hp v0 v3 v4 v5 v7
  · exact clause158 P h hp v0 v1 v2 v5 v6

private theorem clause220 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause19 P h hp v0 v3 v4 v5 v7
  · exact clause85 P h hp v0 v1 v2 v5 v6

private theorem clause221 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause19 P h hp v0 v3 v4 v5 v7
  · exact clause95 P h hp v0 v1 v2 v5 v6

private theorem clause222 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause19 P h hp v0 v3 v4 v5 v7
  · exact clause157 P h hp v0 v1 v2 v5 v6

private theorem clause223 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause19 P h hp v0 v3 v4 v5 v7
  · exact clause159 P h hp v0 v1 v2 v5 v6

private theorem clause224 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause48 P h hp v0 v1 v2 v5 v6
  · exact clause28 P h hp v0 v3 v4 v5 v7

private theorem clause225 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause48 P h hp v0 v1 v2 v5 v6
  · exact clause30 P h hp v0 v3 v4 v5 v7

private theorem clause226 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause48 P h hp v0 v1 v2 v5 v6
  · exact clause184 P h hp v0 v3 v4 v5 v7

private theorem clause227 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause48 P h hp v0 v1 v2 v5 v6
  · exact clause186 P h hp v0 v3 v4 v5 v7

private theorem clause228 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause49 P h hp v0 v1 v2 v5 v6
  · exact clause29 P h hp v0 v3 v4 v5 v7

private theorem clause229 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause49 P h hp v0 v1 v2 v5 v6
  · exact clause31 P h hp v0 v3 v4 v5 v7

private theorem clause230 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause49 P h hp v0 v1 v2 v5 v6
  · exact clause185 P h hp v0 v3 v4 v5 v7

private theorem clause231 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause49 P h hp v0 v1 v2 v5 v6
  · exact clause187 P h hp v0 v3 v4 v5 v7

private theorem clause232 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause58 P h hp v0 v1 v2 v5 v6
  · exact clause28 P h hp v0 v3 v4 v5 v7

private theorem clause233 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause58 P h hp v0 v1 v2 v5 v6
  · exact clause30 P h hp v0 v3 v4 v5 v7

private theorem clause234 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause58 P h hp v0 v1 v2 v5 v6
  · exact clause184 P h hp v0 v3 v4 v5 v7

private theorem clause235 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause58 P h hp v0 v1 v2 v5 v6
  · exact clause186 P h hp v0 v3 v4 v5 v7

private theorem clause236 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause59 P h hp v0 v1 v2 v5 v6
  · exact clause29 P h hp v0 v3 v4 v5 v7

private theorem clause237 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause59 P h hp v0 v1 v2 v5 v6
  · exact clause31 P h hp v0 v3 v4 v5 v7

private theorem clause238 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause59 P h hp v0 v1 v2 v5 v6
  · exact clause185 P h hp v0 v3 v4 v5 v7

private theorem clause239 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause59 P h hp v0 v1 v2 v5 v6
  · exact clause187 P h hp v0 v3 v4 v5 v7

private theorem clause240 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause64 P h hp v0 v1 v2 v5 v6
  · exact clause36 P h hp v0 v3 v4 v5 v7

private theorem clause241 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause64 P h hp v0 v1 v2 v5 v6
  · exact clause46 P h hp v0 v3 v4 v5 v7

private theorem clause242 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause64 P h hp v0 v1 v2 v5 v6
  · exact clause188 P h hp v0 v3 v4 v5 v7

private theorem clause243 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause64 P h hp v0 v1 v2 v5 v6
  · exact clause190 P h hp v0 v3 v4 v5 v7

private theorem clause244 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause65 P h hp v0 v1 v2 v5 v6
  · exact clause37 P h hp v0 v3 v4 v5 v7

private theorem clause245 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause65 P h hp v0 v1 v2 v5 v6
  · exact clause47 P h hp v0 v3 v4 v5 v7

private theorem clause246 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause65 P h hp v0 v1 v2 v5 v6
  · exact clause189 P h hp v0 v3 v4 v5 v7

private theorem clause247 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause65 P h hp v0 v1 v2 v5 v6
  · exact clause191 P h hp v0 v3 v4 v5 v7

private theorem clause248 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause66 P h hp v0 v1 v2 v5 v6
  · exact clause36 P h hp v0 v3 v4 v5 v7

private theorem clause249 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause66 P h hp v0 v1 v2 v5 v6
  · exact clause46 P h hp v0 v3 v4 v5 v7

private theorem clause250 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause66 P h hp v0 v1 v2 v5 v6
  · exact clause188 P h hp v0 v3 v4 v5 v7

private theorem clause251 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause66 P h hp v0 v1 v2 v5 v6
  · exact clause190 P h hp v0 v3 v4 v5 v7

private theorem clause252 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause67 P h hp v0 v1 v2 v5 v6
  · exact clause37 P h hp v0 v3 v4 v5 v7

private theorem clause253 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause67 P h hp v0 v1 v2 v5 v6
  · exact clause47 P h hp v0 v3 v4 v5 v7

private theorem clause254 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause67 P h hp v0 v1 v2 v5 v6
  · exact clause189 P h hp v0 v3 v4 v5 v7

private theorem clause255 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause67 P h hp v0 v1 v2 v5 v6
  · exact clause191 P h hp v0 v3 v4 v5 v7

private theorem clause256 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause144 P h hp v0 v1 v2 v5 v6
  · exact clause28 P h hp v0 v3 v4 v5 v7

private theorem clause257 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause144 P h hp v0 v1 v2 v5 v6
  · exact clause30 P h hp v0 v3 v4 v5 v7

private theorem clause258 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause144 P h hp v0 v1 v2 v5 v6
  · exact clause184 P h hp v0 v3 v4 v5 v7

private theorem clause259 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause144 P h hp v0 v1 v2 v5 v6
  · exact clause186 P h hp v0 v3 v4 v5 v7

private theorem clause260 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause145 P h hp v0 v1 v2 v5 v6
  · exact clause29 P h hp v0 v3 v4 v5 v7

private theorem clause261 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause145 P h hp v0 v1 v2 v5 v6
  · exact clause31 P h hp v0 v3 v4 v5 v7

private theorem clause262 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause145 P h hp v0 v1 v2 v5 v6
  · exact clause185 P h hp v0 v3 v4 v5 v7

private theorem clause263 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause145 P h hp v0 v1 v2 v5 v6
  · exact clause187 P h hp v0 v3 v4 v5 v7

private theorem clause264 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause146 P h hp v0 v1 v2 v5 v6
  · exact clause28 P h hp v0 v3 v4 v5 v7

private theorem clause265 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause146 P h hp v0 v1 v2 v5 v6
  · exact clause30 P h hp v0 v3 v4 v5 v7

private theorem clause266 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause146 P h hp v0 v1 v2 v5 v6
  · exact clause184 P h hp v0 v3 v4 v5 v7

private theorem clause267 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause146 P h hp v0 v1 v2 v5 v6
  · exact clause186 P h hp v0 v3 v4 v5 v7

private theorem clause268 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause147 P h hp v0 v1 v2 v5 v6
  · exact clause29 P h hp v0 v3 v4 v5 v7

private theorem clause269 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause147 P h hp v0 v1 v2 v5 v6
  · exact clause31 P h hp v0 v3 v4 v5 v7

private theorem clause270 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause147 P h hp v0 v1 v2 v5 v6
  · exact clause185 P h hp v0 v3 v4 v5 v7

private theorem clause271 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause147 P h hp v0 v1 v2 v5 v6
  · exact clause187 P h hp v0 v3 v4 v5 v7

private theorem clause272 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause148 P h hp v0 v1 v2 v5 v6
  · exact clause36 P h hp v0 v3 v4 v5 v7

private theorem clause273 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause148 P h hp v0 v1 v2 v5 v6
  · exact clause46 P h hp v0 v3 v4 v5 v7

private theorem clause274 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause148 P h hp v0 v1 v2 v5 v6
  · exact clause188 P h hp v0 v3 v4 v5 v7

private theorem clause275 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause148 P h hp v0 v1 v2 v5 v6
  · exact clause190 P h hp v0 v3 v4 v5 v7

private theorem clause276 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause149 P h hp v0 v1 v2 v5 v6
  · exact clause37 P h hp v0 v3 v4 v5 v7

private theorem clause277 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause149 P h hp v0 v1 v2 v5 v6
  · exact clause47 P h hp v0 v3 v4 v5 v7

private theorem clause278 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause149 P h hp v0 v1 v2 v5 v6
  · exact clause189 P h hp v0 v3 v4 v5 v7

private theorem clause279 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause149 P h hp v0 v1 v2 v5 v6
  · exact clause191 P h hp v0 v3 v4 v5 v7

private theorem clause280 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause150 P h hp v0 v1 v2 v5 v6
  · exact clause36 P h hp v0 v3 v4 v5 v7

private theorem clause281 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause150 P h hp v0 v1 v2 v5 v6
  · exact clause46 P h hp v0 v3 v4 v5 v7

private theorem clause282 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause150 P h hp v0 v1 v2 v5 v6
  · exact clause188 P h hp v0 v3 v4 v5 v7

private theorem clause283 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause150 P h hp v0 v1 v2 v5 v6
  · exact clause190 P h hp v0 v3 v4 v5 v7

private theorem clause284 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause151 P h hp v0 v1 v2 v5 v6
  · exact clause37 P h hp v0 v3 v4 v5 v7

private theorem clause285 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause151 P h hp v0 v1 v2 v5 v6
  · exact clause47 P h hp v0 v3 v4 v5 v7

private theorem clause286 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause151 P h hp v0 v1 v2 v5 v6
  · exact clause189 P h hp v0 v3 v4 v5 v7

private theorem clause287 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause151 P h hp v0 v1 v2 v5 v6
  · exact clause191 P h hp v0 v3 v4 v5 v7

private theorem clause288 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause176 P h hp v0 v3 v4 v5 v7
  · exact clause76 P h hp v0 v1 v2 v5 v6

private theorem clause289 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause176 P h hp v0 v3 v4 v5 v7
  · exact clause78 P h hp v0 v1 v2 v5 v6

private theorem clause290 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause176 P h hp v0 v3 v4 v5 v7
  · exact clause152 P h hp v0 v1 v2 v5 v6

private theorem clause291 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause176 P h hp v0 v3 v4 v5 v7
  · exact clause154 P h hp v0 v1 v2 v5 v6

private theorem clause292 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause177 P h hp v0 v3 v4 v5 v7
  · exact clause77 P h hp v0 v1 v2 v5 v6

private theorem clause293 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause177 P h hp v0 v3 v4 v5 v7
  · exact clause79 P h hp v0 v1 v2 v5 v6

private theorem clause294 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause177 P h hp v0 v3 v4 v5 v7
  · exact clause153 P h hp v0 v1 v2 v5 v6

private theorem clause295 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause177 P h hp v0 v3 v4 v5 v7
  · exact clause155 P h hp v0 v1 v2 v5 v6

private theorem clause296 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause178 P h hp v0 v3 v4 v5 v7
  · exact clause76 P h hp v0 v1 v2 v5 v6

private theorem clause297 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause178 P h hp v0 v3 v4 v5 v7
  · exact clause78 P h hp v0 v1 v2 v5 v6

private theorem clause298 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause178 P h hp v0 v3 v4 v5 v7
  · exact clause152 P h hp v0 v1 v2 v5 v6

private theorem clause299 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause178 P h hp v0 v3 v4 v5 v7
  · exact clause154 P h hp v0 v1 v2 v5 v6

private theorem clause300 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause179 P h hp v0 v3 v4 v5 v7
  · exact clause77 P h hp v0 v1 v2 v5 v6

private theorem clause301 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause179 P h hp v0 v3 v4 v5 v7
  · exact clause79 P h hp v0 v1 v2 v5 v6

private theorem clause302 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause179 P h hp v0 v3 v4 v5 v7
  · exact clause153 P h hp v0 v1 v2 v5 v6

private theorem clause303 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause179 P h hp v0 v3 v4 v5 v7
  · exact clause155 P h hp v0 v1 v2 v5 v6

private theorem clause304 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause180 P h hp v0 v3 v4 v5 v7
  · exact clause84 P h hp v0 v1 v2 v5 v6

private theorem clause305 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause180 P h hp v0 v3 v4 v5 v7
  · exact clause94 P h hp v0 v1 v2 v5 v6

private theorem clause306 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause180 P h hp v0 v3 v4 v5 v7
  · exact clause156 P h hp v0 v1 v2 v5 v6

private theorem clause307 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause180 P h hp v0 v3 v4 v5 v7
  · exact clause158 P h hp v0 v1 v2 v5 v6

private theorem clause308 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause181 P h hp v0 v3 v4 v5 v7
  · exact clause85 P h hp v0 v1 v2 v5 v6

private theorem clause309 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause181 P h hp v0 v3 v4 v5 v7
  · exact clause95 P h hp v0 v1 v2 v5 v6

private theorem clause310 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause181 P h hp v0 v3 v4 v5 v7
  · exact clause157 P h hp v0 v1 v2 v5 v6

private theorem clause311 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = false) (v4 : P.lt 2 6 8 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause181 P h hp v0 v3 v4 v5 v7
  · exact clause159 P h hp v0 v1 v2 v5 v6

private theorem clause312 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause182 P h hp v0 v3 v4 v5 v7
  · exact clause84 P h hp v0 v1 v2 v5 v6

private theorem clause313 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause182 P h hp v0 v3 v4 v5 v7
  · exact clause94 P h hp v0 v1 v2 v5 v6

private theorem clause314 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause182 P h hp v0 v3 v4 v5 v7
  · exact clause156 P h hp v0 v1 v2 v5 v6

private theorem clause315 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause182 P h hp v0 v3 v4 v5 v7
  · exact clause158 P h hp v0 v1 v2 v5 v6

private theorem clause316 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause183 P h hp v0 v3 v4 v5 v7
  · exact clause85 P h hp v0 v1 v2 v5 v6

private theorem clause317 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause183 P h hp v0 v3 v4 v5 v7
  · exact clause95 P h hp v0 v1 v2 v5 v6

private theorem clause318 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = false) (v2 : P.lt 1 6 8 = true) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause183 P h hp v0 v3 v4 v5 v7
  · exact clause157 P h hp v0 v1 v2 v5 v6

private theorem clause319 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 0 6 8 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 6 8 = false) (v3 : P.lt 2 6 7 = true) (v4 : P.lt 2 6 8 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause183 P h hp v0 v3 v4 v5 v7
  · exact clause159 P h hp v0 v1 v2 v5 v6

private theorem clause320 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause192 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause240 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause321 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause193 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause248 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause322 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause194 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause272 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause323 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause195 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause280 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause324 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause196 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause244 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause325 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause197 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause252 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause326 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause198 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause276 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause327 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause199 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause284 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause328 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause200 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause241 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause329 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause201 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause249 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause330 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause202 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause273 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause331 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause203 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause281 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause332 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause204 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause245 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause333 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause205 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause253 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause334 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause206 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause277 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause335 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause207 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause285 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause336 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause224 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause208 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause337 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause225 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause216 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause338 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause226 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause304 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause339 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause227 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause312 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause340 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause228 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause212 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause341 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause229 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause220 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause342 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause230 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause308 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause343 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause231 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause316 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause344 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause232 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause209 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause345 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause233 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause217 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause346 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause234 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause305 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause347 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause235 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause313 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause348 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause236 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause213 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause349 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause237 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause221 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause350 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause238 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause309 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause351 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause239 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause317 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause352 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause256 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause210 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause353 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause257 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause218 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause354 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause258 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause306 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause355 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause259 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause314 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause356 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause260 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause214 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause357 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause261 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause222 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause358 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause262 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause310 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause359 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause263 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause318 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause360 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause264 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause211 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause361 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause265 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause219 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause362 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause266 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause307 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause363 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause267 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause315 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause364 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause268 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause215 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause365 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause269 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause223 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause366 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause270 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause311 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause367 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause271 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause319 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause368 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause288 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause242 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause369 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause289 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause250 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause370 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause290 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause274 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause371 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause291 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause282 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause372 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause292 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause246 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause373 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause293 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause254 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause374 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause294 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause278 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause375 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause295 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause286 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause376 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause296 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause243 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause377 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause297 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause251 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause378 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause298 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause275 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause379 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause299 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause283 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause380 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause300 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause247 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause381 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause301 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause255 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause382 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause302 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause279 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause383 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 0 6 8
  · exact clause303 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause287 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause384 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause358 P h v0 v1 v2 v3 hp v4 v5
  · exact clause320 P h v0 v1 v2 v3 hp v4 v5

private theorem clause385 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause366 P h v0 v1 v2 v3 hp v4 v5
  · exact clause321 P h v0 v1 v2 v3 hp v4 v5

private theorem clause386 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause342 P h v0 v1 v2 v3 hp v4 v5
  · exact clause322 P h v0 v1 v2 v3 hp v4 v5

private theorem clause387 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause350 P h v0 v1 v2 v3 hp v4 v5
  · exact clause323 P h v0 v1 v2 v3 hp v4 v5

private theorem clause388 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause359 P h v0 v1 v2 v3 hp v4 v5
  · exact clause328 P h v0 v1 v2 v3 hp v4 v5

private theorem clause389 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause367 P h v0 v1 v2 v3 hp v4 v5
  · exact clause329 P h v0 v1 v2 v3 hp v4 v5

private theorem clause390 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause343 P h v0 v1 v2 v3 hp v4 v5
  · exact clause330 P h v0 v1 v2 v3 hp v4 v5

private theorem clause391 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause351 P h v0 v1 v2 v3 hp v4 v5
  · exact clause331 P h v0 v1 v2 v3 hp v4 v5

private theorem clause392 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause374 P h v0 v1 v2 v3 hp v4 v5
  · exact clause336 P h v0 v1 v2 v3 hp v4 v5

private theorem clause393 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause382 P h v0 v1 v2 v3 hp v4 v5
  · exact clause337 P h v0 v1 v2 v3 hp v4 v5

private theorem clause394 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause326 P h v0 v1 v2 v3 hp v4 v5
  · exact clause338 P h v0 v1 v2 v3 hp v4 v5

private theorem clause395 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause334 P h v0 v1 v2 v3 hp v4 v5
  · exact clause339 P h v0 v1 v2 v3 hp v4 v5

private theorem clause396 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause375 P h v0 v1 v2 v3 hp v4 v5
  · exact clause344 P h v0 v1 v2 v3 hp v4 v5

private theorem clause397 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause383 P h v0 v1 v2 v3 hp v4 v5
  · exact clause345 P h v0 v1 v2 v3 hp v4 v5

private theorem clause398 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause327 P h v0 v1 v2 v3 hp v4 v5
  · exact clause346 P h v0 v1 v2 v3 hp v4 v5

private theorem clause399 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause335 P h v0 v1 v2 v3 hp v4 v5
  · exact clause347 P h v0 v1 v2 v3 hp v4 v5

private theorem clause400 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause372 P h v0 v1 v2 v3 hp v4 v5
  · exact clause352 P h v0 v1 v2 v3 hp v4 v5

private theorem clause401 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause380 P h v0 v1 v2 v3 hp v4 v5
  · exact clause353 P h v0 v1 v2 v3 hp v4 v5

private theorem clause402 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause324 P h v0 v1 v2 v3 hp v4 v5
  · exact clause354 P h v0 v1 v2 v3 hp v4 v5

private theorem clause403 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause332 P h v0 v1 v2 v3 hp v4 v5
  · exact clause355 P h v0 v1 v2 v3 hp v4 v5

private theorem clause404 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause373 P h v0 v1 v2 v3 hp v4 v5
  · exact clause360 P h v0 v1 v2 v3 hp v4 v5

private theorem clause405 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause381 P h v0 v1 v2 v3 hp v4 v5
  · exact clause361 P h v0 v1 v2 v3 hp v4 v5

private theorem clause406 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause325 P h v0 v1 v2 v3 hp v4 v5
  · exact clause362 P h v0 v1 v2 v3 hp v4 v5

private theorem clause407 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause333 P h v0 v1 v2 v3 hp v4 v5
  · exact clause363 P h v0 v1 v2 v3 hp v4 v5

private theorem clause408 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause356 P h v0 v1 v2 v3 hp v4 v5
  · exact clause368 P h v0 v1 v2 v3 hp v4 v5

private theorem clause409 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause364 P h v0 v1 v2 v3 hp v4 v5
  · exact clause369 P h v0 v1 v2 v3 hp v4 v5

private theorem clause410 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause340 P h v0 v1 v2 v3 hp v4 v5
  · exact clause370 P h v0 v1 v2 v3 hp v4 v5

private theorem clause411 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 2 6 8 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause348 P h v0 v1 v2 v3 hp v4 v5
  · exact clause371 P h v0 v1 v2 v3 hp v4 v5

private theorem clause412 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause357 P h v0 v1 v2 v3 hp v4 v5
  · exact clause376 P h v0 v1 v2 v3 hp v4 v5

private theorem clause413 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause365 P h v0 v1 v2 v3 hp v4 v5
  · exact clause377 P h v0 v1 v2 v3 hp v4 v5

private theorem clause414 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = false) (v1 : P.lt 1 6 8 = false) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause341 P h v0 v1 v2 v3 hp v4 v5
  · exact clause378 P h v0 v1 v2 v3 hp v4 v5

private theorem clause415 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 7 = true) (v1 : P.lt 1 6 8 = true) (v2 : P.lt 2 6 7 = true) (v3 : P.lt 2 6 8 = false) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause349 P h v0 v1 v2 v3 hp v4 v5
  · exact clause379 P h v0 v1 v2 v3 hp v4 v5

private theorem clause416 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause96 P h hp v0 v1 v2 v3 v4
  · exact clause385 P h hp v0 v1 v2 v3 v4

private theorem clause417 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause97 P h hp v0 v1 v2 v3 v4
  · exact clause406 P h hp v0 v1 v2 v3 v4

private theorem clause418 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause106 P h hp v0 v1 v2 v3 v4
  · exact clause389 P h hp v0 v1 v2 v3 v4

private theorem clause419 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause107 P h hp v0 v1 v2 v3 v4
  · exact clause407 P h hp v0 v1 v2 v3 v4

private theorem clause420 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause112 P h hp v0 v1 v2 v3 v4
  · exact clause396 P h hp v0 v1 v2 v3 v4

private theorem clause421 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause113 P h hp v0 v1 v2 v3 v4
  · exact clause411 P h hp v0 v1 v2 v3 v4

private theorem clause422 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause114 P h hp v0 v1 v2 v3 v4
  · exact clause397 P h hp v0 v1 v2 v3 v4

private theorem clause423 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause115 P h hp v0 v1 v2 v3 v4
  · exact clause415 P h hp v0 v1 v2 v3 v4

private theorem clause424 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause160 P h hp v0 v1 v2 v3 v4
  · exact clause409 P h hp v0 v1 v2 v3 v4

private theorem clause425 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause161 P h hp v0 v1 v2 v3 v4
  · exact clause404 P h hp v0 v1 v2 v3 v4

private theorem clause426 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause162 P h hp v0 v1 v2 v3 v4
  · exact clause413 P h hp v0 v1 v2 v3 v4

private theorem clause427 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause163 P h hp v0 v1 v2 v3 v4
  · exact clause405 P h hp v0 v1 v2 v3 v4

private theorem clause428 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause164 P h hp v0 v1 v2 v3 v4
  · exact clause398 P h hp v0 v1 v2 v3 v4

private theorem clause429 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause165 P h hp v0 v1 v2 v3 v4
  · exact clause387 P h hp v0 v1 v2 v3 v4

private theorem clause430 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause166 P h hp v0 v1 v2 v3 v4
  · exact clause399 P h hp v0 v1 v2 v3 v4

private theorem clause431 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause167 P h hp v0 v1 v2 v3 v4
  · exact clause391 P h hp v0 v1 v2 v3 v4

private theorem clause432 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause384 P h hp v0 v1 v2 v3 v4
  · exact clause132 P h hp v0 v1 v2 v3 v4

private theorem clause433 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause386 P h hp v0 v1 v2 v3 v4
  · exact clause169 P h hp v0 v1 v2 v3 v4

private theorem clause434 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause388 P h hp v0 v1 v2 v3 v4
  · exact clause142 P h hp v0 v1 v2 v3 v4

private theorem clause435 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause390 P h hp v0 v1 v2 v3 v4
  · exact clause171 P h hp v0 v1 v2 v3 v4

private theorem clause436 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause392 P h hp v0 v1 v2 v3 v4
  · exact clause124 P h hp v0 v1 v2 v3 v4

private theorem clause437 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause393 P h hp v0 v1 v2 v3 v4
  · exact clause126 P h hp v0 v1 v2 v3 v4

private theorem clause438 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause394 P h hp v0 v1 v2 v3 v4
  · exact clause168 P h hp v0 v1 v2 v3 v4

private theorem clause439 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause395 P h hp v0 v1 v2 v3 v4
  · exact clause170 P h hp v0 v1 v2 v3 v4

private theorem clause440 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause400 P h hp v0 v1 v2 v3 v4
  · exact clause173 P h hp v0 v1 v2 v3 v4

private theorem clause441 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause401 P h hp v0 v1 v2 v3 v4
  · exact clause175 P h hp v0 v1 v2 v3 v4

private theorem clause442 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause402 P h hp v0 v1 v2 v3 v4
  · exact clause133 P h hp v0 v1 v2 v3 v4

private theorem clause443 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause403 P h hp v0 v1 v2 v3 v4
  · exact clause143 P h hp v0 v1 v2 v3 v4

private theorem clause444 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause408 P h hp v0 v1 v2 v3 v4
  · exact clause172 P h hp v0 v1 v2 v3 v4

private theorem clause445 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 6 8 = true) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause410 P h hp v0 v1 v2 v3 v4
  · exact clause125 P h hp v0 v1 v2 v3 v4

private theorem clause446 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = true) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause412 P h hp v0 v1 v2 v3 v4
  · exact clause174 P h hp v0 v1 v2 v3 v4

private theorem clause447 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 1 6 8 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.lt 2 6 8 = false) (v3 : P.sgn 1 6 = 1) (v4 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 7
  · exact clause414 P h hp v0 v1 v2 v3 v4
  · exact clause127 P h hp v0 v1 v2 v3 v4

private theorem clause448 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause416 P h hp v0 v1 v2 v3
  · exact clause432 P h hp v0 v1 v2 v3

private theorem clause449 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause417 P h hp v0 v1 v2 v3
  · exact clause442 P h hp v0 v1 v2 v3

private theorem clause450 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause418 P h hp v0 v1 v2 v3
  · exact clause434 P h hp v0 v1 v2 v3

private theorem clause451 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause419 P h hp v0 v1 v2 v3
  · exact clause443 P h hp v0 v1 v2 v3

private theorem clause452 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause424 P h hp v0 v1 v2 v3
  · exact clause444 P h hp v0 v1 v2 v3

private theorem clause453 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause425 P h hp v0 v1 v2 v3
  · exact clause440 P h hp v0 v1 v2 v3

private theorem clause454 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause426 P h hp v0 v1 v2 v3
  · exact clause446 P h hp v0 v1 v2 v3

private theorem clause455 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause427 P h hp v0 v1 v2 v3
  · exact clause441 P h hp v0 v1 v2 v3

private theorem clause456 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause433 P h hp v0 v1 v2 v3
  · exact clause429 P h hp v0 v1 v2 v3

private theorem clause457 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause435 P h hp v0 v1 v2 v3
  · exact clause431 P h hp v0 v1 v2 v3

private theorem clause458 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause436 P h hp v0 v1 v2 v3
  · exact clause420 P h hp v0 v1 v2 v3

private theorem clause459 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause437 P h hp v0 v1 v2 v3
  · exact clause422 P h hp v0 v1 v2 v3

private theorem clause460 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause438 P h hp v0 v1 v2 v3
  · exact clause428 P h hp v0 v1 v2 v3

private theorem clause461 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = true) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause439 P h hp v0 v1 v2 v3
  · exact clause430 P h hp v0 v1 v2 v3

private theorem clause462 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 2 6 8 = true) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause445 P h hp v0 v1 v2 v3
  · exact clause421 P h hp v0 v1 v2 v3

private theorem clause463 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 7 = true) (v1 : P.lt 2 6 8 = false) (v2 : P.sgn 1 6 = 1) (v3 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 1 6 8
  · exact clause447 P h hp v0 v1 v2 v3
  · exact clause423 P h hp v0 v1 v2 v3

private theorem clause464 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.sgn 1 6 = -1) (v2 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause448 P h hp v0 v1 v2
  · exact clause459 P h hp v0 v1 v2

private theorem clause465 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.sgn 1 6 = 1) (v2 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause449 P h hp v0 v1 v2
  · exact clause463 P h hp v0 v1 v2

private theorem clause466 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.sgn 1 6 = -1) (v2 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause452 P h hp v0 v1 v2
  · exact clause461 P h hp v0 v1 v2

private theorem clause467 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.sgn 1 6 = 1) (v2 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause453 P h hp v0 v1 v2
  · exact clause457 P h hp v0 v1 v2

private theorem clause468 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.sgn 1 6 = 1) (v2 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause456 P h hp v0 v1 v2
  · exact clause455 P h hp v0 v1 v2

private theorem clause469 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.sgn 1 6 = -1) (v2 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause458 P h hp v0 v1 v2
  · exact clause450 P h hp v0 v1 v2

private theorem clause470 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 8 = false) (v1 : P.sgn 1 6 = -1) (v2 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause460 P h hp v0 v1 v2
  · exact clause454 P h hp v0 v1 v2

private theorem clause471 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.lt 2 6 8 = true) (v1 : P.sgn 1 6 = 1) (v2 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause462 P h hp v0 v1 v2
  · exact clause451 P h hp v0 v1 v2

private theorem clause472 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.sgn 1 6 = -1) (v1 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause464 P h hp v0 v1
  · exact clause469 P h hp v0 v1

private theorem clause473 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.sgn 1 6 = 1) (v1 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause465 P h hp v0 v1
  · exact clause471 P h hp v0 v1

private theorem clause474 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.sgn 1 6 = 1) (v1 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause468 P h hp v0 v1
  · exact clause467 P h hp v0 v1

private theorem clause475 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.sgn 1 6 = -1) (v1 : P.sgn 2 6 = 1) : False := by
  cases hp : P.lt 2 6 8
  · exact clause470 P h hp v0 v1
  · exact clause466 P h hp v0 v1

private theorem clause476 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.sgn 2 6 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause474 P h hp v0
  · exact clause472 P h hp v0

private theorem clause477 (P : Pattern eightVertex3) (h : Satisfies P) (v0 : P.sgn 2 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause473 P h hp v0
  · exact clause475 P h hp v0

private theorem clause478 (P : Pattern eightVertex3) (h : Satisfies P)  : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause477 P h hp
  · exact clause476 P h hp

theorem eight_vertex_case_3 (P : Pattern eightVertex3) : ¬ Satisfies P := by
  intro h
  exact clause478 P h
theorem eight_vertex_entry_3 : (instances 8)[3]? =
    some ("dumbbell_3_3_3_rot1", eightVertex3) := rfl

end Thrackle

#print axioms Thrackle.eight_vertex_case_3
#print axioms Thrackle.eight_vertex_entry_3
