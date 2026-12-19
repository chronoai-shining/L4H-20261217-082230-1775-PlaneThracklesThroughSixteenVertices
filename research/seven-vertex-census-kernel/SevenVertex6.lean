import SevenVertexSupport
namespace Thrackle
def sevenVertex6 : Inst := ⟨7, #[(0, 2), (2, 1), (0, 3), (3, 4), (4, 1), (0, 5), (5, 6), (6, 1)], [(0, [0, 2, 5]), (1, [1, 4, 7])]⟩
open SevenVertexSupport

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 0 3 7 = true) : False := by
  have rev0 := P.not_lt 0 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 0 7 4 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause1 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = false) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 2 4 7 = true) : False := by
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 2 7 6 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause2 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 3 1 7 = false) (v2 : P.lt 3 0 7 = true) : False := by
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 0 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause3 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 5 6 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 3 5 7 = true) : False := by
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 3 7 6 5 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause4 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.lt 4 5 6 = true) (v2 : P.lt 4 2 6 = false) : False := by
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 5 6 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause5 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.lt 4 5 6 = false) (v2 : P.lt 4 2 6 = true) : False := by
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 6 5 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause6 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 6 2 4 = false) : False := by
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 2 3 4 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause7 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 2 3 = false) (v1 : P.lt 6 3 4 = false) (v2 : P.lt 6 2 4 = true) : False := by
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 6 4 3 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause8 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 2 3 = true) (v2 : P.lt 7 0 3 = false) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 0 2 3 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause9 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 7 0 3 = true) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 3 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 7 3 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

private theorem clause10 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 0 4 = -1) (v2 : P.lt 0 4 7 = true) : False := by
  have h88 := h.k1 0 (by decide) 1 1 4 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause11 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 0 4 = 1) : False := by
  have h88 := h.k1 0 (by decide) 1 1 4 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have equation := h88
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1] at equation

private theorem clause12 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause13 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = 1) (v4 : P.lt 0 3 4 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause14 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = -1) (v4 : P.lt 0 3 4 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause15 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause16 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) (v3 : P.lt 0 3 4 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause17 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) (v3 : P.lt 0 3 4 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause18 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = 1) : False := by
  have h90 := k2Parity P 0 1 4 1 4 3 4 <|
    h.k2 0 (by decide) 1 4 1 4 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have equation := h90
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause19 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = -1) : False := by
  have h90 := k2Parity P 0 1 4 1 4 3 4 <|
    h.k2 0 (by decide) 1 4 1 4 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 0 3 (by decide)
  have equation := h90
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause20 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 0 3 = true) (v3 : P.lt 3 0 7 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = 1) (v6 : P.lt 0 3 7 = false) : False := by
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
  have rev6 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have equation := h93
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause21 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 6 = -1) : False := by
  have h95 := k2Parity P 0 1 5 1 7 5 6 <|
    h.k2 0 (by decide) 1 5 1 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause22 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 6 = 1) (v4 : P.lt 0 6 7 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause23 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 6 = -1) (v4 : P.lt 0 6 7 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause24 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  have h95 := k2Parity P 0 1 5 1 7 5 6 <|
    h.k2 0 (by decide) 1 5 1 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause25 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 5 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 6 = -1) : False := by
  have h95 := k2Parity P 0 1 5 1 7 5 6 <|
    h.k2 0 (by decide) 1 5 1 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause26 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 5 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  have h95 := k2Parity P 0 1 5 1 7 5 6 <|
    h.k2 0 (by decide) 1 5 1 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have rev3 := P.sgn_anti 0 6 (by decide)
  have equation := h95
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause27 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 0 6 = -1) (v3 : P.lt 0 6 7 = false) : False := by
  have h96 := k2Parity P 0 1 6 1 7 6 7 <|
    h.k2 0 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause28 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 6 7 = false) : False := by
  have h96 := k2Parity P 0 1 6 1 7 6 7 <|
    h.k2 0 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause29 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 0 6 = -1) (v3 : P.lt 0 6 7 = true) : False := by
  have h96 := k2Parity P 0 1 6 1 7 6 7 <|
    h.k2 0 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have rev3 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause30 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 0 6 = 1) : False := by
  have h96 := k2Parity P 0 1 6 1 7 6 7 <|
    h.k2 0 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause31 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 0 6 = -1) : False := by
  have h96 := k2Parity P 0 1 6 1 7 6 7 <|
    h.k2 0 (by decide) 1 6 1 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 0 6 (by decide)
  have equation := h96
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause32 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 0 4 = -1) (v3 : P.lt 0 3 4 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause33 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 0 4 = 1) : False := by
  have h101 := k2Parity P 0 3 4 2 3 3 4 <|
    h.k2 0 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause34 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 0 4 = -1) : False := by
  have h101 := k2Parity P 0 3 4 2 3 3 4 <|
    h.k2 0 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := h101
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause35 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 0 4 = -1) (v3 : P.lt 0 3 4 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause36 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.lt 0 6 7 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause37 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 0 7 = 1) : False := by
  have h106 := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have equation := h106
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause38 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 0 7 = -1) : False := by
  have h106 := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 0 7 (by decide)
  have equation := h106
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause39 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.lt 0 6 7 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause40 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 0 7 = -1) (v3 : P.lt 0 6 7 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause41 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 0 7 = 1) (v3 : P.lt 0 6 7 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause42 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.sgn 1 2 = 1) : False := by
  have h107 := h.k1 1 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 5 (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have equation := h107
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1] at equation

private theorem clause43 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 1 3 = -1) (v3 : P.lt 1 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause44 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 1 3 = 1) : False := by
  have h108 := k2Parity P 1 0 3 0 2 2 3 <|
    h.k2 1 (by decide) 0 3 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have equation := h108
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause45 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 2 1 4 = false) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 1 3 = 1) (v4 : P.lt 1 2 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause46 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.lt 2 1 4 = true) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 1 3 = -1) : False := by
  have h109 := k2Parity P 1 0 4 0 2 3 4 <|
    h.k2 1 (by decide) 0 4 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 2 (by decide)
  have rev3 := P.sgn_anti 1 3 (by decide)
  have equation := h109
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause47 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 1 7 = true) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 1 6 = -1) (v4 : P.lt 1 5 6 = false) : False := by
  have h115 := k2Parity P 1 0 6 0 5 6 7 <|
    h.k2 1 (by decide) 0 6 0 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 5 (by decide)
  have rev3 := P.sgn_anti 1 6 (by decide)
  have rev4 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have equation := h115
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation

private theorem clause48 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 1 3 = -1) (v3 : P.lt 1 2 3 = false) : False := by
  have h120 := k2Parity P 1 3 4 2 3 3 4 <|
    h.k2 1 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have equation := h120
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause49 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = true) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 1 3 = 1) (v3 : P.lt 1 2 3 = false) : False := by
  have h120 := k2Parity P 1 3 4 2 3 3 4 <|
    h.k2 1 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have equation := h120
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause50 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = true) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 1 3 = 1) (v3 : P.lt 1 2 3 = true) : False := by
  have h120 := k2Parity P 1 3 4 2 3 3 4 <|
    h.k2 1 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have rev3 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have equation := h120
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause51 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 1 2 = -1) (v1 : P.sgn 2 7 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.lt 2 1 4 = false) : False := by
  have h126 := h.k1 2 (by decide) 1 1 4 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 2 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have equation := h126
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause52 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 1 2 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  have h128 := k2Parity P 2 2 1 0 1 1 7 <|
    h.k2 2 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 1 2 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h128
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause53 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) : False := by
  have h129 := k2Parity P 2 2 1 0 1 4 7 <|
    h.k2 2 (by decide) 2 1 0 1 4 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 2 (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have equation := h129
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4] at equation

private theorem clause54 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.lt 2 4 7 = true) : False := by
  have h136 := k2Parity P 2 1 4 1 7 3 4 <|
    h.k2 2 (by decide) 1 4 1 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 1 2 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h136
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause55 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 2 1 7 = false) (v5 : P.sgn 2 4 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause56 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 7 2 5 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.lt 2 4 7 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.lt 2 4 6 = true) (v8 : P.lt 2 6 7 = false) : False := by
  have h140 := k2Parity P 2 1 5 4 7 5 6 <|
    h.k2 2 (by decide) 1 5 4 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 6 (by decide)
  have rev7 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev8 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h140
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7, ← rev8, v8] at equation

private theorem clause57 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.lt 7 2 5 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.lt 2 4 7 = true) (v7 : P.sgn 2 6 = -1) (v8 : P.lt 2 4 6 = true) (v9 : P.lt 2 6 7 = false) : False := by
  have h140 := k2Parity P 2 1 5 4 7 5 6 <|
    h.k2 2 (by decide) 1 5 4 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 7 (by decide)
  have rev6 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 6 (by decide)
  have rev8 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev9 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h140
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8, ← rev9, v9] at equation

private theorem clause58 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 6 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 7 = -1) (v3 : P.lt 2 4 7 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.lt 2 4 6 = false) (v6 : P.lt 2 6 7 = false) : False := by
  have h141 := k2Parity P 2 1 6 4 7 6 7 <|
    h.k2 2 (by decide) 1 6 4 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 4 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev6 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have equation := h141
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5, ← rev6, v6] at equation

private theorem clause59 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 2 4 7 = true) (v5 : P.sgn 2 6 = -1) : False := by
  have h141 := k2Parity P 2 1 6 4 7 6 7 <|
    h.k2 2 (by decide) 1 6 4 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have equation := h141
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause60 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 2 4 6 = true) : False := by
  have h142 := k2Parity P 2 4 5 3 4 5 6 <|
    h.k2 2 (by decide) 4 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have equation := h142
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause61 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 2 3 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 2 4 6 = true) (v7 : P.sgn 2 7 = 1) (v8 : P.lt 2 4 7 = true) : False := by
  have h143 := k2Parity P 2 4 6 3 4 6 7 <|
    h.k2 2 (by decide) 4 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 7 (by decide)
  have rev8 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h143
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause62 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 2 3 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.lt 2 4 6 = true) (v6 : P.sgn 2 7 = 1) (v7 : P.lt 2 4 7 = true) : False := by
  have h143 := k2Parity P 2 4 6 3 4 6 7 <|
    h.k2 2 (by decide) 4 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 4 (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 2 7 (by decide)
  have rev7 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h143
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause63 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 2 3 = true) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.lt 2 4 6 = true) (v7 : P.sgn 2 7 = 1) (v8 : P.lt 2 4 7 = true) : False := by
  have h143 := k2Parity P 2 4 6 3 4 6 7 <|
    h.k2 2 (by decide) 4 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 4 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 2 7 (by decide)
  have rev8 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have equation := h143
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause64 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 2 5 = false) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 2 7 = 1) : False := by
  have h144 := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause65 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 2 5 = false) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 2 7 = -1) : False := by
  have h144 := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have equation := h144
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause66 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 3 = 1) (v1 : P.sgn 3 5 = 1) : False := by
  have h145 := h.k1 3 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 3 (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have equation := h145
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1] at equation

private theorem clause67 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 1 3 = -1) (v1 : P.sgn 3 7 = 1) (v2 : P.lt 3 1 7 = true) : False := by
  have h146 := h.k1 3 (by decide) 1 1 4 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 3 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.not_lt 3 1 7 (by decide) (by decide) (by decide)
  have equation := h146
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1, ← rev2, v2] at equation

private theorem clause68 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 1 3 = 1) (v1 : P.sgn 3 7 = 1) : False := by
  have h146 := h.k1 3 (by decide) 1 1 4 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 3 (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have equation := h146
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1] at equation

private theorem clause69 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 3 = 1) (v3 : P.lt 3 0 1 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause70 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = true) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 3 = -1) : False := by
  have h147 := k2Parity P 3 0 2 0 2 0 1 <|
    h.k2 3 (by decide) 0 2 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 2 3 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 3 (by decide)
  have rev2 := P.sgn_anti 1 3 (by decide)
  have equation := h147
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause71 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 7 0 3 = false) (v2 : P.lt 1 2 3 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 1 3 = -1) (v6 : P.lt 3 0 1 = false) (v7 : P.sgn 3 7 = 1) (v8 : P.lt 3 0 7 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause72 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 3 = -1) (v2 : P.sgn 1 3 = -1) (v3 : P.lt 3 0 1 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause73 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 3 = 1) (v3 : P.lt 3 0 1 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause74 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 7 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  have h175 := k2Parity P 3 1 6 4 7 6 7 <|
    h.k2 3 (by decide) 1 6 4 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 7 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h175
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause75 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 4 0 2 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause76 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.lt 4 0 2 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause77 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 5 1 4 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 4 5 = 1) (v4 : P.lt 4 2 5 = false) (v5 : P.sgn 0 4 = -1) : False := by
  have h186 := k2Parity P 4 0 2 2 5 0 1 <|
    h.k2 4 (by decide) 0 2 2 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 1 4 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 4 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have rev4 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev5 := P.sgn_anti 0 4 (by decide)
  have equation := h186
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause78 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 5 3 4 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 4 5 = 1) (v3 : P.lt 4 2 5 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause79 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 2 1 4 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation

private theorem clause80 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 4 = false) (v2 : P.lt 5 3 4 = false) (v3 : P.lt 6 3 4 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 4 5 = 1) (v6 : P.lt 4 2 5 = false) (v7 : P.sgn 4 6 = -1) (v8 : P.lt 4 2 6 = false) : False := by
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
  have rev8 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have equation := h193
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8] at equation

private theorem clause81 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.sgn 5 7 = -1) (v2 : P.lt 5 1 7 = false) (v3 : P.sgn 4 5 = -1) : False := by
  have h196 := h.k1 5 (by decide) 1 1 4 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 5 (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.not_lt 5 1 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 4 5 (by decide)
  have equation := h196
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3] at equation

private theorem clause82 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 1 5 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 1 7 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause83 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 4 5 6 = true) (v2 : P.sgn 1 5 = 1) (v3 : P.sgn 4 5 = 1) (v4 : P.lt 5 1 4 = false) (v5 : P.sgn 5 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause84 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 4 5 = 1) : False := by
  have h212 := k2Parity P 5 3 4 2 3 3 4 <|
    h.k2 5 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 5 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 3 5 (by decide)
  have rev2 := P.sgn_anti 4 5 (by decide)
  have equation := h212
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause85 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 2 6 = 1) : False := by
  have h215 := h.k1 6 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 6 (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have equation := h215
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1] at equation

private theorem clause86 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 1 6 = -1) (v1 : P.sgn 4 6 = 1) : False := by
  have h216 := h.k1 6 (by decide) 1 1 4 7 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 1 6 (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have equation := h216
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1] at equation

private theorem clause87 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 5 6 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 1 6 = -1) : False := by
  have h223 := k2Parity P 6 0 2 0 5 0 1 <|
    h.k2 6 (by decide) 0 2 0 5 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have equation := h223
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause88 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 4 6 = 1) (v6 : P.lt 6 2 4 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause89 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 5 6 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  have h233 := k2Parity P 6 0 3 2 5 2 3 <|
    h.k2 6 (by decide) 0 3 2 5 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h233
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause90 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 3 5 6 = false) (v3 : P.lt 4 5 6 = false) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 4 6 = 1) : False := by
  have h234 := k2Parity P 6 0 4 2 5 3 4 <|
    h.k2 6 (by decide) 0 4 2 5 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 4 5 6 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 6 (by decide)
  have rev5 := P.sgn_anti 3 6 (by decide)
  have rev6 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev7 := P.sgn_anti 4 6 (by decide)
  have equation := h234
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation

private theorem clause91 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 1 6 = 1) (v3 : P.lt 6 0 1 = false) : False := by
  have h236 := k2Parity P 6 2 1 0 1 1 7 <|
    h.k2 6 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h236
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause92 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 1 6 = -1) (v3 : P.lt 6 0 1 = true) : False := by
  have h236 := k2Parity P 6 2 1 0 1 1 7 <|
    h.k2 6 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h236
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause93 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.sgn 0 6 = 1) (v2 : P.sgn 1 6 = 1) (v3 : P.lt 6 0 1 = true) : False := by
  have h236 := k2Parity P 6 2 1 0 1 1 7 <|
    h.k2 6 (by decide) 2 1 0 1 1 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 6 (by decide)
  have rev2 := P.sgn_anti 1 6 (by decide)
  have rev3 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have equation := h236
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause94 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 6 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 3 6 7 = false) (v4 : P.sgn 4 6 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.lt 6 3 4 = true) : False := by
  have h244 := k2Parity P 6 1 3 4 7 2 3 <|
    h.k2 6 (by decide) 1 3 4 7 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.sgn_anti 2 6 (by decide)
  have rev6 := P.sgn_anti 3 6 (by decide)
  have rev7 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h244
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause95 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 3 6 = 1) : False := by
  have h245 := k2Parity P 6 1 4 4 7 3 4 <|
    h.k2 6 (by decide) 1 4 4 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h245
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause96 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 6 7 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 3 6 = -1) : False := by
  have h245 := k2Parity P 6 1 4 4 7 3 4 <|
    h.k2 6 (by decide) 1 4 4 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 4 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have equation := h245
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2] at equation

private theorem clause97 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 6 2 3 = false) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 6 3 4 = true) : False := by
  have h246 := k2Parity P 6 3 4 2 3 3 4 <|
    h.k2 6 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h246
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause98 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 6 2 3 = true) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 6 3 4 = false) : False := by
  have h246 := k2Parity P 6 3 4 2 3 3 4 <|
    h.k2 6 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
  have equation := h246
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause99 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 6 2 3 = true) (v4 : P.sgn 4 6 = 1) (v5 : P.lt 6 2 4 = false) : False := by
  have h246 := k2Parity P 6 3 4 2 3 3 4 <|
    h.k2 6 (by decide) 3 4 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 6 (by decide)
  have rev2 := P.sgn_anti 3 6 (by decide)
  have rev3 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 4 6 (by decide)
  have rev5 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
  have equation := h246
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause100 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 5 7 = -1) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 5 = true) : False := by
  have h247 := h.k1 7 (by decide) 0 0 2 5 0 (by decide) (by decide) (by decide)
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 5 7 (by decide)
  have rev2 := P.not_lt 7 0 5 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have equation := h247
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

private theorem clause101 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 7 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 7 0 2 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause102 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 2 7 = 1) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 3 7 = 1) (v5 : P.lt 7 2 3 = true) : False := by
  have h249 := k2Parity P 7 0 3 0 2 2 3 <|
    h.k2 7 (by decide) 0 3 0 2 2 3 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 7 (by decide)
  have rev2 := P.sgn_anti 2 7 (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h249
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation

private theorem clause103 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 0 4 7 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) (v6 : P.lt 7 2 3 = true) : False := by
  have h250 := k2Parity P 7 0 4 0 2 3 4 <|
    h.k2 7 (by decide) 0 4 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 3 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 4 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 4 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 0 7 (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 3 7 (by decide)
  have rev6 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have equation := h250
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause104 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 5 7 = -1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause105 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 6 7 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 5 7 = 1) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation

private theorem clause106 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 5 1 7 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 0 5 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause107 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 0 5 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause108 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 2 3 = false) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause109 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 7 = false) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 3 7 = -1) (v3 : P.lt 7 2 3 = true) : False := by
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
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

private theorem clause110 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 3 5 7 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 3 7 = -1) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 5 7 = 1) (v7 : P.lt 7 2 5 = true) : False := by
  have h264 := k2Parity P 7 3 5 2 3 5 6 <|
    h.k2 7 (by decide) 3 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 2 6 7 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 3 5 7 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 3 6 7 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.sgn_anti 3 7 (by decide)
  have rev5 := P.not_lt 7 2 3 (by decide) (by decide) (by decide)
  have rev6 := P.sgn_anti 5 7 (by decide)
  have rev7 := P.not_lt 7 2 5 (by decide) (by decide) (by decide)
  have equation := h264
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex6,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation

private theorem clause111 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 1 2 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 2 1 7
  · exact clause55 P h v0 v2 v4 v5 hp v6
  · exact clause101 P h hp v3 v5 v1

private theorem clause112 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.lt 3 0 7 = true) (v2 : P.sgn 1 3 = -1) (v3 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 1 7
  · exact clause2 P h v0 hp v1
  · exact clause67 P h v2 v3 hp

private theorem clause113 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 3 5 6 = false) (v2 : P.lt 3 6 7 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 2 5 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 5 7
  · exact clause110 P h v0 hp v2 v5 v6 v3 v7 v4
  · exact clause3 P h v1 v2 hp

private theorem clause114 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 6 3 4 = false) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 4 5 = 1) (v7 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 5 3 4
  · exact clause80 P h v0 v3 hp v4 v5 v6 v1 v7 v2
  · exact clause78 P h hp v5 v6 v1

private theorem clause115 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 5 6 = false) (v1 : P.lt 2 1 4 = false) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 5 6 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 4 5 = 1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 4
  · exact clause83 P h v0 v3 v5 v7 hp v8
  · exact clause77 P h v1 hp v6 v7 v2 v4

private theorem clause116 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 4 5 = 1) : False := by
  rcases P.sgn_val 3 5 (by decide) with hp | hp
  · exact clause66 P h v1 hp
  · exact clause84 P h v0 hp v2

private theorem clause117 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 3 7 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 4 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause0 P h v0 hp v1
  · exact clause10 P h v2 v3 hp

private theorem clause118 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 4 7
  · exact clause103 P h v0 hp v1 v3 v5 v6 v2
  · exact clause10 P h v3 v4 hp

private theorem clause119 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 5 1 7 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 1 6 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause47 P h v1 v0 v3 v4 hp
  · exact clause87 P h hp v2 v4

private theorem clause120 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 4 5 = 1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 1 5 6
  · exact clause115 P h hp v0 v1 v2 v3 v5 v7 v8 v9
  · exact clause87 P h hp v4 v6

private theorem clause121 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 3 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = 1) (v6 : P.sgn 1 3 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause20 P h v1 v2 v3 hp v4 v5 v0
  · exact clause112 P h v1 hp v6 v7

private theorem clause122 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 0 3 = false) (v5 : P.sgn 0 3 = 1) (v6 : P.sgn 1 3 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 3 0 7
  · exact clause71 P h v0 v4 v1 v3 v5 v6 v2 v7 hp
  · exact clause112 P h v2 hp v6 v7

private theorem clause123 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 4 5 6 = false) (v3 : P.lt 6 2 3 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause90 P h v0 v1 hp v2 v4 v5 v3 v6
  · exact clause89 P h hp v4 v5

private theorem clause124 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 3 6 7 = false) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 7 2 5 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 5 6
  · exact clause113 P h v0 hp v1 v2 v3 v4 v6 v8
  · exact clause89 P h hp v5 v7

private theorem clause125 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 5 (by decide) with hp | hp
  · exact clause114 P h v0 v1 v2 v4 v5 v7 hp v8
  · exact clause81 P h v6 v9 v3 hp

private theorem clause126 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 5 (by decide) with hp | hp
  · exact clause116 P h v0 v2 hp
  · exact clause81 P h v3 v4 v1 hp

private theorem clause127 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 5 (by decide) with hp | hp
  · exact clause120 P h v0 v1 v2 v4 v5 v6 v7 v8 hp v9
  · exact clause81 P h v6 v9 v3 hp

private theorem clause128 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause94 P h v2 v0 v1 hp v6 v4 v5 v3
  · exact clause96 P h hp v6 v5

private theorem clause129 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.lt 7 2 5 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 7 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) (v8 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 3 6 7
  · exact clause124 P h v0 hp v1 v2 v3 v4 v5 v6 v8
  · exact clause95 P h hp v7 v6

private theorem clause130 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = 1) (v6 : P.sgn 1 3 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause8 P h v2 v3 hp
  · exact clause121 P h v0 v1 v2 hp v4 v5 v6 v7

private theorem clause131 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 3 = 1) (v6 : P.sgn 1 3 = -1) (v7 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause122 P h v0 v1 v2 v4 hp v5 v6 v7
  · exact clause9 P h v3 v4 hp

private theorem clause132 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 3 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 0 3
  · exact clause122 P h v0 v1 v2 v4 hp v6 v7 v8
  · exact clause121 P h v0 v2 v3 hp v5 v6 v7 v8

private theorem clause133 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause102 P h hp v3 v5 v1 v6 v2
  · exact clause117 P h v0 hp v3 v4

private theorem clause134 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 7 2 3 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause118 P h hp v1 v2 v3 v4 v5 v6
  · exact clause117 P h v0 hp v3 v4

private theorem clause135 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 3 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause130 P h hp v1 v2 v3 v4 v6 v7 v8
  · exact clause117 P h v0 hp v4 v5

private theorem clause136 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 1 3 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause131 P h hp v1 v2 v3 v4 v7 v8 v9
  · exact clause117 P h v0 hp v5 v6

private theorem clause137 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 1 3 = -1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 0 3 7
  · exact clause132 P h hp v1 v2 v3 v4 v5 v7 v8 v9
  · exact clause117 P h v0 hp v5 v6

private theorem clause138 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 5 1 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause82 P h v1 hp v3 v0
  · exact clause42 P h hp v2

private theorem clause139 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 5 1 7 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 1 2 = 1) (v4 : P.sgn 1 6 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause119 P h v0 v1 v2 hp v4
  · exact clause42 P h hp v3

private theorem clause140 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 5 1 7 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.sgn 1 2 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause125 P h v0 v1 v2 v3 v4 v5 hp v7 v8 v9
  · exact clause42 P h hp v6

private theorem clause141 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.lt 5 1 7 = false) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 1 2 = 1) (v4 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause126 P h v0 v1 v2 hp v4
  · exact clause42 P h hp v3

private theorem clause142 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 5 6 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 2 = 1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 5 (by decide) with hp | hp
  · exact clause127 P h v0 v1 v2 v3 v4 v5 hp v7 v8 v9
  · exact clause42 P h hp v6

private theorem clause143 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 5 6
  · exact clause5 P h v2 hp v3
  · exact clause88 P h v0 v3 v1 hp v5 v6 v4

private theorem clause144 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 5 1 7 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 2 = 1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 5 6
  · exact clause5 P h v1 hp v2
  · exact clause142 P h v0 v1 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause145 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 4 5 6
  · exact clause123 P h v0 v2 hp v3 v4 v5 v6
  · exact clause4 P h v1 hp v2

private theorem clause146 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause138 P h hp v0 v2 v3
  · exact clause106 P h hp v1 v3 v0

private theorem clause147 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 1 2 = 1) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause138 P h hp v1 v3 v5
  · exact clause139 P h hp v0 v2 v3 v4

private theorem clause148 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 6 3 4 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 1 6 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause140 P h v0 v1 v2 hp v4 v5 v7 v9 v10 v11
  · exact clause139 P h hp v3 v6 v7 v8

private theorem clause149 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 4 2 5 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 1 2 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause141 P h v0 hp v2 v4 v6
  · exact clause139 P h hp v1 v3 v4 v5

private theorem clause150 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 1 4 = false) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 0 1 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 2 = 1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 5 1 7
  · exact clause144 P h v0 v1 v2 hp v4 v5 v6 v7 v8 v9
  · exact clause139 P h hp v3 v5 v6 v7

private theorem clause151 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 4 2 5 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 4 = 1) (v7 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause64 P h hp v7 v5
  · exact clause56 P h v3 v4 hp v6 v5 v1 v7 v0 v2

private theorem clause152 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 2 6 7 = false) (v3 : P.lt 4 2 5 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 2 6 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause64 P h hp v8 v6
  · exact clause57 P h v3 v4 v5 hp v7 v6 v1 v8 v0 v2

private theorem clause153 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 6 7 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 2 7 = 1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 6 = -1) (v7 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause64 P h hp v3 v2
  · exact clause129 P h v0 v1 hp v2 v3 v4 v5 v6 v7

private theorem clause154 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 7 2 5
  · exact clause65 P h hp v4 v3
  · exact clause100 P h v2 v5 v1 v3 v0 hp

private theorem clause155 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 2 3 = false) (v1 : P.lt 6 2 4 = true) (v2 : P.sgn 3 7 = -1) (v3 : P.sgn 3 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause7 P h v0 hp v1
  · exact clause74 P h hp v2 v3

private theorem clause156 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause7 P h v1 hp v2
  · exact clause97 P h v0 v3 v4 v1 v5 hp

private theorem clause157 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 6 7 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause7 P h v3 hp v4
  · exact clause128 P h v0 v1 v2 hp v5 v6 v7

private theorem clause158 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 2 4 = false) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 6 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause98 P h v0 v3 v4 v1 v5 hp
  · exact clause6 P h v1 hp v2

private theorem clause159 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 1 6 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause148 P h v0 v1 v2 v3 v5 hp v6 v7 v8 v9 v10 v11
  · exact clause6 P h v4 hp v5

private theorem clause160 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 2 = 1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) (v12 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause148 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v11 v12
  · exact clause74 P h hp v9 v10

private theorem clause161 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 1 6 = -1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 3 4
  · exact clause148 P h v0 v1 v2 v3 v5 hp v6 v7 v8 v9 v12 v13
  · exact clause97 P h v0 v10 v11 v4 v12 hp

private theorem clause162 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause1 P h v1 hp v2
  · exact clause104 P h v0 hp v4 v5 v3 v6

private theorem clause163 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause1 P h v1 hp v2
  · exact clause105 P h v0 hp v4 v5 v3 v6

private theorem clause164 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause58 P h v3 v7 v6 v2 v8 v1 hp
  · exact clause104 P h v0 hp v5 v6 v4 v9

private theorem clause166 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 4 6 = 1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause143 P h v1 hp v2 v3 v4 v8 v9
  · exact clause105 P h v0 hp v6 v7 v5 v10

private theorem clause167 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 5 = false) (v4 : P.lt 4 2 6 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause151 P h v1 v2 hp v3 v4 v7 v8 v9
  · exact clause105 P h v0 hp v6 v7 v5 v10

private theorem clause168 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 5 = true) (v4 : P.lt 4 2 6 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause152 P h v1 v2 hp v3 v4 v5 v8 v9 v10
  · exact clause105 P h v0 hp v7 v8 v6 v11

private theorem clause169 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 7 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) (v9 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause153 P h hp v2 v4 v5 v6 v7 v8 v9
  · exact clause105 P h v0 hp v3 v4 v1 v9

private theorem clause171 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 6 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 6 7
  · exact clause157 P h v1 hp v2 v3 v4 v8 v9 v10
  · exact clause105 P h v0 hp v6 v7 v5 v11

private theorem clause172 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.sgn 0 6 = 1) (v3 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause91 P h v0 v2 hp v1
  · exact clause86 P h hp v3

private theorem clause174 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause93 P h v0 v2 hp v1
  · exact clause92 P h v0 v2 hp v1

private theorem clause175 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 6 = 1) (v4 : P.sgn 1 2 = 1) (v5 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause91 P h v0 v3 hp v1
  · exact clause147 P h v1 v2 v3 v4 hp v5

private theorem clause176 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 4 2 5 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.sgn 0 3 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 1 2 = 1) (v6 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause91 P h v0 v4 hp v2
  · exact clause149 P h v1 v2 v3 v4 v5 hp v6

private theorem clause177 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 1 4 = false) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 0 1 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause91 P h v0 v6 hp v4
  · exact clause150 P h v1 v2 v3 v4 v5 v6 v7 hp v8 v9

private theorem clause178 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 6 2 3 = true) (v6 : P.lt 6 2 4 = false) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause91 P h v0 v7 hp v4
  · exact clause159 P h v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11

private theorem clause179 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 3 6 = 1) (v11 : P.sgn 4 6 = -1) (v12 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause91 P h v0 v6 hp v4
  · exact clause160 P h v1 v2 v3 v4 v5 v6 v7 hp v8 v9 v10 v11 v12

private theorem clause180 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.lt 6 2 4 = false) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 6 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 1 6 (by decide) with hp | hp
  · exact clause91 P h v0 v7 hp v4
  · exact clause161 P h v1 v2 v3 v4 v5 v6 v7 v8 hp v9 v10 v11 v12 v13

private theorem clause181 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause45 P h v1 hp v2 v3 v0
  · exact clause50 P h hp v2 v3 v0

private theorem clause182 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 3 0 1 = true) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 1 3 = -1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause48 P h hp v2 v3 v0
  · exact clause46 P h v1 hp v2 v3

private theorem clause185 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.sgn 1 2 = -1) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause51 P h v1 v3 v4 hp
  · exact clause49 P h hp v1 v2 v0

private theorem clause188 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 2 = -1) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause79 P h v0 hp v2 v5
  · exact clause49 P h hp v3 v4 v1

private theorem clause190 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 0 1 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 1 4
  · exact clause177 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9
  · exact clause75 P h hp v5 v8 v1

private theorem clause191 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 5 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 4 6 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause145 P h v0 v1 v2 v3 v5 hp v6
  · exact clause99 P h v0 v5 hp v3 v6 v4

private theorem clause192 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 7 = -1) (v5 : P.sgn 4 6 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause155 P h v1 v2 v4 hp
  · exact clause156 P h v0 v1 v2 v3 hp v5

private theorem clause193 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 2 4 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause169 P h v0 v4 v5 v6 v7 v8 v9 hp v10 v11
  · exact clause158 P h v1 v2 v3 v8 hp v10

private theorem clause195 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause155 P h v3 v4 v9 hp
  · exact clause171 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v10 v11

private theorem clause196 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 5 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 6 2 3 = false) (v6 : P.lt 6 2 4 = false) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 3 6 (by decide) with hp | hp
  · exact clause179 P h v0 v1 v2 v3 v4 v6 v7 v8 v9 v11 hp v12 v13
  · exact clause180 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 hp v12 v13

private theorem clause197 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause60 P h v4 hp v2 v5 v9 v10 v1
  · exact clause176 P h v0 hp v3 v6 v7 v8 v11

private theorem clause198 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 2 6 = -1) (v10 : P.sgn 4 6 = 1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause166 P h v0 v1 hp v3 v4 v5 v6 v7 v9 v10 v11
  · exact clause168 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v11

private theorem clause199 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 4 6 = 1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause167 P h v0 v1 v2 hp v3 v6 v7 v8 v9 v10 v12
  · exact clause191 P h v1 hp v3 v4 v5 v10 v11

private theorem clause200 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 4 6 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause178 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9 v10 v11
  · exact clause176 P h v0 hp v3 v6 v7 v8 v11

private theorem clause201 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 0 1 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 3 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause190 P h v0 v1 hp v2 v3 v4 v6 v7 v8 v9
  · exact clause176 P h v0 hp v3 v5 v6 v7 v9

private theorem clause202 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 4 6 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 5
  · exact clause196 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9 v10 v11 v12 v13
  · exact clause176 P h v0 hp v3 v6 v7 v8 v13

private theorem clause203 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause172 P h v0 v2 v5 hp
  · exact clause192 P h v1 v3 v4 v6 v7 hp

private theorem clause205 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 6 = -1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause195 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10
  · exact clause192 P h v1 v3 v4 v8 v9 hp

private theorem clause206 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause198 P h v0 v1 v2 v3 v5 v6 v8 v9 v10 v11 hp v13
  · exact clause193 P h v0 v1 v4 v5 v6 v7 v8 v9 v11 v12 hp v13

private theorem clause207 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 2 6 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause199 P h v0 v1 v2 v3 v4 v5 v6 v8 v9 v10 v11 hp v13
  · exact clause193 P h v0 v1 v4 v5 v6 v7 v8 v9 v11 v12 hp v13

private theorem clause208 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause172 P h v0 v3 v7 hp
  · exact clause200 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 hp v10

private theorem clause209 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 4 = -1) (v10 : P.sgn 2 6 = -1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 4 6 (by decide) with hp | hp
  · exact clause172 P h v0 v3 v7 hp
  · exact clause202 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12

private theorem clause210 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 7 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v3 hp
  · exact clause59 P h v1 v2 v5 v4 v0 hp

private theorem clause211 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v6 hp
  · exact clause61 P h v3 v5 v2 v4 v8 hp v0 v7 v1

private theorem clause212 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v5 hp
  · exact clause62 P h v3 v4 v2 v7 hp v0 v6 v1

private theorem clause213 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v6 hp
  · exact clause63 P h v3 v5 v2 v4 v8 hp v0 v7 v1

private theorem clause215 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 2 7 = -1) (v8 : P.sgn 2 4 = -1) (v9 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause154 P h v4 v5 v6 v7 hp v9
  · exact clause164 P h v0 v1 v2 v3 v4 v6 v7 v8 hp v9

private theorem clause216 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 1 2 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause154 P h v6 v7 v8 v12 hp v14
  · exact clause197 P h v0 v1 v2 v3 v4 v5 v9 v10 v11 v13 hp v14

private theorem clause217 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause154 P h v5 v6 v7 v9 hp v11
  · exact clause203 P h v0 v1 v2 v3 v4 v8 hp v10

private theorem clause220 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v7 hp
  · exact clause205 P h v0 v1 v2 v3 v4 v5 v6 v8 hp v9 v10

private theorem clause221 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v9 hp
  · exact clause206 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 hp v12 v13

private theorem clause222 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 2 3 = false) (v8 : P.sgn 0 7 = 1) (v9 : P.sgn 0 6 = -1) (v10 : P.sgn 2 7 = 1) (v11 : P.sgn 2 4 = 1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = 1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause85 P h v9 hp
  · exact clause207 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v10 v11 hp v12 v13

private theorem clause223 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 3 = false) (v5 : P.lt 6 2 4 = false) (v6 : P.lt 7 0 2 = true) (v7 : P.lt 7 0 5 = true) (v8 : P.sgn 0 7 = -1) (v9 : P.sgn 0 3 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 1 2 = 1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 4 = -1) (v14 : P.sgn 3 7 = -1) (v15 : P.sgn 5 7 = -1) : False := by
  rcases P.sgn_val 2 6 (by decide) with hp | hp
  · exact clause154 P h v6 v7 v8 v12 hp v15
  · exact clause209 P h v0 v1 v2 v3 v4 v5 v9 v10 v11 v13 hp v14 v15

private theorem clause224 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 3 0 1 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause15 P h v1 hp v2 v3
  · exact clause35 P h hp v3 v2 v0

private theorem clause226 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause32 P h hp v3 v2 v0
  · exact clause12 P h v1 hp v2 v3

private theorem clause229 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause33 P h hp v3 v2
  · exact clause14 P h v1 hp v2 v3 v0

private theorem clause230 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 3 = -1) (v3 : P.sgn 1 2 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause33 P h hp v2 v1
  · exact clause53 P h hp v0 v3 v5 v4

private theorem clause231 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = true) (v1 : P.lt 3 0 1 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 3 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause34 P h hp v3 v2
  · exact clause13 P h v1 hp v2 v3 v0

private theorem clause233 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = 1) (v3 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause34 P h hp v2 v1
  · exact clause76 P h v0 v1 v3 hp

private theorem clause235 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 1 2 = 1) (v7 : P.sgn 2 4 = -1) (v8 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 0 2
  · exact clause34 P h hp v4 v3
  · exact clause201 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause236 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause211 P h v1 v2 v3 hp v4 v6 v8 v9 v10
  · exact clause222 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause237 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause212 P h v1 v2 v3 hp v6 v8 v9 v10
  · exact clause221 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12

private theorem clause238 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 2 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause217 P h v0 v1 v3 hp v4 v5 v6 v7 v9 v11 v13 v14
  · exact clause216 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v14

private theorem clause239 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 2 3 = false) (v7 : P.sgn 0 7 = 1) (v8 : P.sgn 0 6 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 4 = 1) (v11 : P.sgn 3 7 = -1) (v12 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause220 P h v0 v1 v3 hp v4 v5 v7 v8 v9 v11 v12
  · exact clause213 P h v1 v2 v3 hp v4 v6 v8 v9 v10

private theorem clause240 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 2 4 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 3 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 2 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 3 7 = -1) (v14 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 2 3
  · exact clause223 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  · exact clause208 P h v0 v1 v2 v3 hp v4 v8 v9 v10 v12 v14

private theorem clause241 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause236 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause239 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause242 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 4 2 6 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 2 3 = false) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 4 = 1) (v10 : P.sgn 3 7 = -1) (v11 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause237 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause210 P h v2 v3 hp v7 v8 v9

private theorem clause243 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 2 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 6 2 4
  · exact clause240 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  · exact clause238 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause244 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 2 4 7 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 3 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 2 = 1) (v11 : P.sgn 2 7 = -1) (v12 : P.sgn 2 4 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause215 P h v0 v1 v2 hp v4 v5 v6 v11 v12 v13
  · exact clause235 P h v0 hp v3 v7 v8 v9 v10 v12 v13

private theorem clause245 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 2 4 7 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 2 3 = false) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 7 = -1) (v10 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause241 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause242 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9 v10

private theorem clause246 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 2 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 4 2 6
  · exact clause243 P h v0 v1 hp v2 v3 v4 v5 v7 v8 v9 v10 v11 v12 v13
  · exact clause235 P h v0 hp v2 v6 v7 v8 v9 v11 v13

private theorem clause247 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 2 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause162 P h v0 hp v1 v3 v5 v10 v13
  · exact clause246 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause248 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 7 = -1) (v9 : P.sgn 5 7 = 1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause163 P h v0 hp v1 v2 v4 v6 v9
  · exact clause245 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9

private theorem clause249 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 2 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 3 7 = -1) (v13 : P.sgn 5 7 = -1) : False := by
  cases hp : P.lt 2 4 6
  · exact clause244 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v13
  · exact clause246 P h v0 hp v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause250 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 1 2 = 1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause146 P h v1 v2 v3 hp
  · exact clause107 P h v0 v2 hp v1

private theorem clause251 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 2 3 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause248 P h v0 v1 v2 v3 v5 v6 v7 v8 v9 hp
  · exact clause107 P h v0 v5 hp v4

private theorem clause252 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 7 = true) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 2 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause175 P h v0 v2 v4 v8 v9 hp
  · exact clause247 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp

private theorem clause253 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 2 4 7 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 2 = 1) (v10 : P.sgn 2 7 = -1) (v11 : P.sgn 2 4 = -1) (v12 : P.sgn 3 7 = -1) : False := by
  rcases P.sgn_val 5 7 (by decide) with hp | hp
  · exact clause175 P h v0 v2 v4 v8 v9 hp
  · exact clause249 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 hp

private theorem clause254 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 1 2 3 = false) (v1 : P.lt 7 2 3 = false) (v2 : P.sgn 1 2 = 1) (v3 : P.sgn 2 7 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause108 P h hp v3 v5 v1
  · exact clause54 P h v0 v1 v2 v3 v4 hp

private theorem clause255 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 7 2 3 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 4 = 1) (v8 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause108 P h hp v6 v8 v2
  · exact clause251 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8

private theorem clause256 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 7 2 3 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause109 P h hp v4 v5 v1
  · exact clause134 P h v0 hp v1 v2 v3 v4 v5

private theorem clause257 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 0 6 = 1) (v8 : P.sgn 1 2 = 1) (v9 : P.sgn 2 7 = -1) (v10 : P.sgn 2 4 = -1) (v11 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 2 4 7
  · exact clause253 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  · exact clause252 P h v0 hp v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11

private theorem clause258 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 3 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause136 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v9
  · exact clause133 P h v0 v3 hp v4 v5 v8 v9

private theorem clause259 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 3 = -1) (v8 : P.sgn 3 7 = 1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause137 P h v0 v1 v2 v3 hp v4 v5 v6 v7 v8
  · exact clause135 P h v0 v2 v3 hp v4 v5 v6 v7 v8

private theorem clause260 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 2 = 1) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 4 = -1) (v7 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause254 P h v1 hp v4 v5 v6 v7
  · exact clause256 P h v0 hp v2 v3 v5 v7

private theorem clause261 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 2 = -1) (v7 : P.sgn 2 7 = 1) (v8 : P.sgn 2 4 = 1) (v9 : P.sgn 3 7 = -1) : False := by
  cases hp : P.lt 7 2 3
  · exact clause255 P h v0 v2 hp v3 v4 v5 v7 v8 v9
  · exact clause111 P h v1 v2 hp v4 v6 v7 v8

private theorem clause263 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 2 3 = false) (v3 : P.lt 3 0 1 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.lt 7 0 5 = true) (v7 : P.sgn 0 7 = -1) (v8 : P.sgn 0 4 = -1) (v9 : P.sgn 0 3 = 1) (v10 : P.sgn 0 6 = 1) (v11 : P.sgn 1 2 = 1) (v12 : P.sgn 1 3 = -1) (v13 : P.sgn 2 7 = -1) (v14 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause259 P h v0 v2 v3 v5 v7 v8 v9 v12 hp
  · exact clause257 P h v1 v4 v5 v6 v7 v8 v9 v10 v11 v13 v14 hp

private theorem clause265 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 1 3 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause258 P h v0 v1 v2 v3 v4 v5 v6 v8 v9 hp
  · exact clause260 P h v0 v1 v4 v5 v7 v9 v10 hp

private theorem clause266 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 1 2 = 1) (v8 : P.sgn 1 3 = -1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause259 P h v0 v1 v2 v3 v4 v5 v6 v8 hp
  · exact clause260 P h v0 v1 v4 v5 v7 v9 v10 hp

private theorem clause267 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 6 = -1) (v6 : P.sgn 1 2 = -1) (v7 : P.sgn 1 3 = 1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 3 7 (by decide) with hp | hp
  · exact clause68 P h v7 hp
  · exact clause261 P h v0 v1 v2 v3 v4 v5 v6 v8 v9 hp

private theorem clause269 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 2 3 = false) (v3 : P.lt 3 0 1 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 3 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 2 = 1) (v11 : P.sgn 1 3 = -1) (v12 : P.sgn 2 7 = -1) (v13 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause52 P h hp v10 v12
  · exact clause263 P h v0 v1 v2 v3 v4 hp v5 v6 v7 v8 v9 v10 v11 v12 v13

private theorem clause271 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 1 2 = -1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 2 7 = 1) (v10 : P.sgn 2 4 = 1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause230 P h hp v4 v5 v7 v9 v10
  · exact clause267 P h v0 v1 hp v2 v3 v6 v7 v8 v9 v10

private theorem clause273 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 3 = 1) (v6 : P.sgn 1 2 = 1) (v7 : P.sgn 1 3 = -1) (v8 : P.sgn 2 7 = 1) (v9 : P.sgn 2 4 = -1) : False := by
  cases hp : P.lt 7 0 2
  · exact clause265 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause266 P h v0 v1 v2 hp v3 v4 v5 v6 v7 v8 v9

private theorem clause275 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 1 2 3 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 1 2 = -1) (v8 : P.sgn 1 3 = 1) (v9 : P.sgn 2 4 = 1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause271 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9
  · exact clause185 P h v1 v7 v8 hp v9

private theorem clause278 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 2 3 = false) (v3 : P.lt 3 0 1 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 3 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 2 = 1) (v11 : P.sgn 1 3 = -1) (v12 : P.sgn 2 4 = -1) : False := by
  rcases P.sgn_val 2 7 (by decide) with hp | hp
  · exact clause273 P h v0 v2 v3 v6 v7 v8 v10 v11 hp v12
  · exact clause269 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp v12

private theorem clause279 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 2 3 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause275 P h v1 v2 v3 v4 v5 v6 v7 v8 v9 hp
  · exact clause188 P h v0 v2 v5 v8 v9 hp

private theorem clause282 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 1 2 3 = false) (v3 : P.lt 3 0 1 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 7 0 5 = true) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 4 = -1) (v8 : P.sgn 0 3 = 1) (v9 : P.sgn 0 6 = 1) (v10 : P.sgn 1 2 = 1) (v11 : P.sgn 1 3 = -1) : False := by
  rcases P.sgn_val 2 4 (by decide) with hp | hp
  · exact clause233 P h v0 v7 v8 hp
  · exact clause278 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 hp

private theorem clause283 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 1 3 = -1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause43 P h v0 v2 v3 hp
  · exact clause70 P h hp v1 v3

private theorem clause284 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause69 P h hp v1 v3 v0
  · exact clause181 P h hp v0 v2 v3

private theorem clause285 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 3 = 1) (v2 : P.sgn 1 2 = -1) (v3 : P.sgn 1 3 = -1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause182 P h hp v0 v2 v3
  · exact clause70 P h hp v1 v3

private theorem clause286 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 1 2 = -1) (v9 : P.sgn 1 3 = 1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause279 P h v0 v1 hp v3 v4 v5 v6 v7 v8 v9
  · exact clause181 P h hp v2 v8 v9

private theorem clause288 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 2 = 1) (v10 : P.sgn 1 3 = -1) : False := by
  cases hp : P.lt 1 2 3
  · exact clause282 P h v0 v1 hp v2 v3 v4 v5 v6 v7 v8 v9 v10
  · exact clause70 P h hp v7 v10

private theorem clause289 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause250 P h v0 v2 v3 hp
  · exact clause44 P h v1 hp v4

private theorem clause290 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 1 3 = -1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause250 P h v0 v2 v3 hp
  · exact clause283 P h v1 v4 hp v5

private theorem clause291 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) (v9 : P.sgn 1 3 = -1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause288 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp v9
  · exact clause283 P h v2 v7 hp v9

private theorem clause292 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause250 P h v0 v2 v3 hp
  · exact clause284 P h v1 v4 hp v5

private theorem clause293 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 1 3 = -1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause250 P h v0 v2 v3 hp
  · exact clause285 P h v1 v4 hp v5

private theorem clause294 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 0 6 = -1) (v8 : P.sgn 1 3 = 1) : False := by
  rcases P.sgn_val 1 2 (by decide) with hp | hp
  · exact clause250 P h v1 v3 v4 hp
  · exact clause286 P h v0 v1 v2 v3 v4 v5 v6 v7 hp v8

private theorem clause296 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 4 = 1) (v6 : P.sgn 0 3 = -1) (v7 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause294 P h v0 v1 v2 v3 v4 v5 v6 v7 hp
  · exact clause72 P h v0 v6 hp v2

private theorem clause298 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause292 P h v0 v1 v2 v3 v4 hp
  · exact clause290 P h v0 v1 v2 v3 v4 hp

private theorem clause299 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 3 4 = false) (v1 : P.lt 0 6 7 = false) (v2 : P.lt 3 0 1 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 5 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 0 4 = -1) (v7 : P.sgn 0 3 = 1) (v8 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause73 P h v0 v7 hp v2
  · exact clause291 P h v0 v1 v2 v3 v4 v5 v6 v7 v8 hp

private theorem clause300 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = true) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = 1) : False := by
  rcases P.sgn_val 1 3 (by decide) with hp | hp
  · exact clause289 P h v0 v1 v2 v3 hp
  · exact clause293 P h v0 v1 v2 v3 v4 hp

private theorem clause301 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause16 P h v0 v1 v2 hp
  · exact clause226 P h hp v0 v1 v2

private theorem clause302 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause224 P h hp v0 v1 v2
  · exact clause17 P h v0 v1 v2 hp

private theorem clause303 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 3 = -1) (v6 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause296 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause229 P h hp v1 v4 v5

private theorem clause304 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 3 = 1) (v7 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 3 4
  · exact clause299 P h hp v0 v1 v2 v3 v4 v5 v6 v7
  · exact clause231 P h hp v1 v5 v6

private theorem clause305 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 0 3 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause11 P h v1 hp
  · exact clause18 P h v0 hp v2

private theorem clause306 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = false) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 0 3 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause11 P h v1 hp
  · exact clause301 P h v0 hp v2

private theorem clause307 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 0 3 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause303 P h v0 v1 v2 v3 hp v4 v5
  · exact clause301 P h v1 hp v4

private theorem clause309 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 3 0 1 = true) (v1 : P.sgn 0 3 = -1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause19 P h v0 hp v1
  · exact clause302 P h v0 hp v1

private theorem clause310 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 3 0 1 = false) (v2 : P.lt 6 0 1 = false) (v3 : P.lt 7 0 5 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 3 = 1) (v6 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 4 (by decide) with hp | hp
  · exact clause11 P h v4 hp
  · exact clause304 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause311 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 3 = 1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause298 P h v0 hp v1 v2 v3
  · exact clause300 P h v0 hp v1 v2 v3

private theorem clause312 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 0 3 = -1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause306 P h hp v0 v1
  · exact clause309 P h hp v1

private theorem clause313 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 3 = -1) (v4 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause307 P h v0 hp v1 v2 v3 v4
  · exact clause309 P h hp v3

private theorem clause314 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 3 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 3 0 1
  · exact clause310 P h v0 hp v1 v2 v3 v4 v5
  · exact clause305 P h hp v3 v4

private theorem clause315 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 7 0 5 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 3 (by decide) with hp | hp
  · exact clause314 P h v0 v1 v2 v3 hp v4
  · exact clause312 P h v3 hp

private theorem clause316 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 0 6 7 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 3 (by decide) with hp | hp
  · exact clause311 P h v0 v1 v2 hp
  · exact clause313 P h v0 v1 v2 hp v3

private theorem clause317 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause27 P h v0 v2 v3 hp
  · exact clause36 P h v1 v3 v2 hp

private theorem clause318 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause28 P h v0 v2 v3 hp
  · exact clause39 P h v1 v3 v2 hp

private theorem clause319 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause40 P h v1 v3 v2 hp
  · exact clause29 P h v0 v2 v3 hp

private theorem clause320 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause41 P h v1 v3 v2 hp
  · exact clause174 P h hp v0 v3

private theorem clause321 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause315 P h hp v0 v1 v2 v3
  · exact clause22 P h v0 v1 v2 v3 hp

private theorem clause322 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 5 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 0 6 7
  · exact clause316 P h hp v1 v2 v3
  · exact clause23 P h v0 v1 v2 v3 hp

private theorem clause323 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause21 P h hp v0 v1 v2
  · exact clause319 P h hp v0 v1 v2

private theorem clause324 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause24 P h hp v0 v1 v2
  · exact clause320 P h hp v0 v1 v2

private theorem clause325 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause317 P h hp v0 v1 v2
  · exact clause25 P h hp v0 v1 v2

private theorem clause326 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = false) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause318 P h hp v0 v1 v2
  · exact clause26 P h hp v0 v1 v2

private theorem clause327 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 0 7 = -1) (v2 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause321 P h hp v0 v1 v2
  · exact clause30 P h hp v1 v2

private theorem clause328 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.lt 7 0 5 = true) (v1 : P.sgn 0 7 = 1) (v2 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 6 0 1
  · exact clause322 P h hp v0 v1 v2
  · exact clause31 P h hp v1 v2

private theorem clause329 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 7 0 5
  · exact clause37 P h hp v1 v0
  · exact clause328 P h hp v0 v1

private theorem clause330 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 7 0 5
  · exact clause38 P h hp v1 v0
  · exact clause327 P h hp v0 v1

private theorem clause331 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 0 6 = -1) : False := by
  cases hp : P.lt 7 0 5
  · exact clause325 P h hp v0 v1
  · exact clause323 P h hp v0 v1

private theorem clause332 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 0 6 = 1) : False := by
  cases hp : P.lt 7 0 5
  · exact clause326 P h hp v0 v1
  · exact clause324 P h hp v0 v1

private theorem clause333 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause332 P h hp v0
  · exact clause330 P h hp v0

private theorem clause334 (P : Pattern sevenVertex6) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) : False := by
  rcases P.sgn_val 0 7 (by decide) with hp | hp
  · exact clause329 P h hp v0
  · exact clause331 P h hp v0

private theorem clause335 (P : Pattern sevenVertex6) (h : Satisfies P)  : False := by
  rcases P.sgn_val 0 6 (by decide) with hp | hp
  · exact clause333 P h hp
  · exact clause334 P h hp

theorem seven_vertex_case_6 (P : Pattern sevenVertex6) : ¬ Satisfies P := by
  intro h
  exact clause335 P h
theorem seven_vertex_entry_6 : (instances 7)[6]? =
    some ("theta_2_3_3_rot0", sevenVertex6) := rfl

end Thrackle

#print axioms Thrackle.seven_vertex_case_6
#print axioms Thrackle.seven_vertex_entry_6
