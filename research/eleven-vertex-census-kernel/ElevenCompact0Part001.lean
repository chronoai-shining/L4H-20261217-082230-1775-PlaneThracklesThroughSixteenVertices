import ElevenCompact0Part000

namespace Thrackle.CensusElevenCompact0

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem clause0 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

theorem clause1 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

theorem clause2 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 5 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

theorem clause3 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) : False := by
  have rev0 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 9 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

theorem clause4 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 10 1 2 = true) (v2 : P.lt 10 0 2 = false) : False := by
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 10 0 1 2 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

theorem clause5 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.lt 10 0 2 = true) : False := by
  have rev0 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := P.lt_trans 10 2 1 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation

theorem clause6 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = -1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 0 4 (by decide)
  have equation := k2Parity P 0 2 3 1 2 3 4 <|
    h.k2 0 (by decide) 2 3 1 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

theorem clause7 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause8 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause9 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause10 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause11 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause12 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = -1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause13 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = false) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = 1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause14 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 4 0 2 = true) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 0 5 = -1) : False := by
  have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 4 (by decide)
  have rev5 := P.sgn_anti 0 5 (by decide)
  have equation := k2Parity P 0 2 4 1 2 4 5 <|
    h.k2 0 (by decide) 2 4 1 2 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause15 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause16 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause17 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause18 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause19 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause20 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause21 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause22 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause23 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause24 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause25 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = -1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause26 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 6 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
  have rev0 := P.not_lt 5 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 5 (by decide)
  have rev5 := P.sgn_anti 0 6 (by decide)
  have equation := k2Parity P 0 2 5 1 2 5 6 <|
    h.k2 0 (by decide) 2 5 1 2 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause27 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause28 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause29 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause30 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause31 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause32 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause33 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause34 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause35 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause36 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause37 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause38 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause39 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause40 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 0 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause41 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = 1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause42 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 7 0 1 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 6 = -1) (v5 : P.sgn 0 7 = -1) : False := by
  have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 6 (by decide)
  have rev5 := P.sgn_anti 0 7 (by decide)
  have equation := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause43 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause44 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause45 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause46 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause47 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause48 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause49 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause50 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause51 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause52 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause53 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause54 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause55 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause56 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 0 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause57 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause58 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 7 = 1) (v5 : P.sgn 0 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 7 (by decide)
  have rev5 := P.sgn_anti 0 8 (by decide)
  have equation := k2Parity P 0 2 7 1 2 7 8 <|
    h.k2 0 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause59 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 8 = -1) (v5 : P.sgn 0 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 1 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 8 (by decide)
  have rev5 := P.sgn_anti 0 9 (by decide)
  have equation := k2Parity P 0 2 8 1 2 8 9 <|
    h.k2 0 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

end Thrackle.CensusElevenCompact0
