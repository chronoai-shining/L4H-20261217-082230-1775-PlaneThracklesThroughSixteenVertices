import ElevenCompact21Part001

namespace Thrackle.CensusElevenCompact21

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem clause60 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause61 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause62 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause63 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause64 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause65 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause66 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = 1) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause67 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 8 1 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 8 = -1) : False := by
  have rev0 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 7 (by decide)
  have rev5 := P.sgn_anti 2 8 (by decide)
  have equation := k2Parity P 2 0 7 0 1 7 8 <|
    h.k2 2 (by decide) 0 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause68 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause69 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause70 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause71 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause72 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause73 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause74 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause75 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause76 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause77 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause78 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause79 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause80 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause81 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.sgn 2 8 = -1) (v5 : P.sgn 2 9 = 1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause82 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = -1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause83 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 8 1 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.sgn 2 8 = 1) (v5 : P.sgn 2 9 = 1) : False := by
  have rev0 := P.not_lt 8 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 8 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 8 (by decide)
  have rev5 := P.sgn_anti 2 9 (by decide)
  have equation := k2Parity P 2 0 8 0 1 8 9 <|
    h.k2 2 (by decide) 0 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause84 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause85 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause86 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = true) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause87 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 10 0 2 = true) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause88 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 10 0 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause89 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 10 0 2 = false) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause90 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 10 0 2 = true) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 10 1 2 = false) (v4 : P.sgn 2 9 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  have rev0 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 2 9 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 9 0 1 9 10 <|
    h.k2 2 (by decide) 0 9 0 1 9 10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

theorem clause91 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.lt 10 1 2 = false) (v2 : P.sgn 2 10 = 1) : False := by
  have rev0 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 10 0 1 10 11 <|
    h.k2 2 (by decide) 0 10 0 1 10 11 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

theorem clause92 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 10 1 2 = true) (v2 : P.sgn 2 10 = 1) : False := by
  have rev0 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have rev2 := P.sgn_anti 2 10 (by decide)
  have equation := k2Parity P 2 0 10 0 1 10 11 <|
    h.k2 2 (by decide) 0 10 0 1 10 11 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, ← rev1, v1, rev2, v2] at equation

theorem clause93 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 2 3 4 = false) : False := by
  have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 0 3 0 3 3 4 <|
    h.k2 2 (by decide) 0 3 0 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

theorem clause94 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.lt 2 3 4 = true) : False := by
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have rev3 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have equation := k2Parity P 2 0 3 1 3 3 4 <|
    h.k2 2 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation

theorem clause95 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) (v1 : P.sgn 2 3 = -1) (v2 : P.sgn 2 4 = 1) : False := by
  have rev0 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 3 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := k2Parity P 2 0 3 1 3 3 4 <|
    h.k2 2 (by decide) 0 3 1 3 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, rev1, v1, rev2, v2] at equation

theorem clause96 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 1 4 = 1) : False := by
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have equation := h.k1 4 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1] at equation

theorem clause97 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 1 4 = 1) (v2 : P.lt 4 0 1 = false) : False := by
  have rev0 := P.sgn_anti 0 4 (by decide)
  have rev1 := P.sgn_anti 1 4 (by decide)
  have rev2 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
  have equation := h.k1 4 (by decide) 0 0 1 3 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2] at equation

theorem clause98 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 2 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = -1) : False := by
  have rev0 := P.not_lt 2 3 4 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 0 4 (by decide)
  have rev2 := P.sgn_anti 2 4 (by decide)
  have equation := k2Parity P 4 0 1 0 3 0 2 <|
    h.k2 4 (by decide) 0 1 0 3 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, ← rev0, v0, rev1, v1, rev2, v2] at equation

theorem clause99 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 1 7 = 1) (v2 : P.lt 7 0 1 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 1 0 1 0 2 <|
    h.k2 7 (by decide) 0 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

theorem clause100 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 1 7 = -1) (v2 : P.lt 7 0 1 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 1 0 1 0 2 <|
    h.k2 7 (by decide) 0 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

theorem clause101 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 1 7 = -1) (v2 : P.lt 7 0 1 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 1 0 1 0 2 <|
    h.k2 7 (by decide) 0 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

theorem clause102 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 1 7 = -1) (v2 : P.lt 7 0 1 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = false) (v5 : P.lt 7 1 2 = true) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 2 0 1 1 2 <|
    h.k2 7 (by decide) 0 2 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

theorem clause103 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 1 7 = -1) (v2 : P.lt 7 0 1 = true) (v3 : P.sgn 2 7 = -1) (v4 : P.lt 7 0 2 = true) (v5 : P.lt 7 1 2 = false) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 2 0 1 1 2 <|
    h.k2 7 (by decide) 0 2 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

theorem clause104 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 1 7 = -1) (v2 : P.lt 7 0 1 = false) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 2 0 1 1 2 <|
    h.k2 7 (by decide) 0 2 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

theorem clause105 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 1 7 = -1) (v2 : P.lt 7 0 1 = true) (v3 : P.sgn 2 7 = 1) (v4 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 1 7 (by decide)
  have rev2 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 7 (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 0 2 0 1 1 2 <|
    h.k2 7 (by decide) 0 2 0 1 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

theorem clause106 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 1 7 = -1) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 1 2 0 2 1 2 <|
    h.k2 7 (by decide) 1 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

theorem clause107 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 1 7 = -1) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 1 2 0 2 1 2 <|
    h.k2 7 (by decide) 1 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

theorem clause108 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.sgn 2 7 = 1) (v2 : P.sgn 1 7 = 1) (v3 : P.lt 7 1 2 = true) (v4 : P.lt 7 0 2 = true) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.sgn_anti 1 7 (by decide)
  have rev3 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have rev4 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 1 2 0 2 1 2 <|
    h.k2 7 (by decide) 1 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, ← rev4, v4] at equation

theorem clause109 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 1 7 = 1) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 1 2 = false) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 1 2 0 2 1 2 <|
    h.k2 7 (by decide) 1 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

theorem clause110 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.sgn 2 7 = 1) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 1 7 = 1) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 1 2 = true) : False := by
  have rev0 := P.sgn_anti 0 7 (by decide)
  have rev1 := P.sgn_anti 2 7 (by decide)
  have rev2 := P.not_lt 7 0 2 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 1 7 (by decide)
  have rev4 := P.not_lt 7 0 1 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 7 1 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 7 1 2 0 2 1 2 <|
    h.k2 7 (by decide) 1 2 0 2 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

theorem clause111 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.sgn 1 9 = -1) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 2 9 = 1) (v4 : P.lt 9 0 2 = true) (v5 : P.lt 9 1 2 = false) : False := by
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 1 9 (by decide)
  have rev2 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 9 (by decide)
  have rev4 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have rev5 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 9 0 1 0 1 0 2 <|
    h.k2 9 (by decide) 0 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation

theorem clause112 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.sgn 1 9 = 1) (v2 : P.lt 9 0 1 = true) (v3 : P.sgn 2 9 = 1) (v4 : P.lt 9 0 2 = true) : False := by
  have rev0 := P.sgn_anti 0 9 (by decide)
  have rev1 := P.sgn_anti 1 9 (by decide)
  have rev2 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
  have rev3 := P.sgn_anti 2 9 (by decide)
  have rev4 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
  have equation := k2Parity P 9 0 1 0 1 0 2 <|
    h.k2 9 (by decide) 0 1 0 1 0 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation

theorem clause113 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.sgn 2 10 = -1) (v2 : P.lt 10 0 2 = true) : False := by
  have rev0 := P.sgn_anti 0 10 (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h.k1 10 (by decide) 1 0 11 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2] at equation

theorem clause114 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.sgn 2 10 = -1) : False := by
  have rev0 := P.sgn_anti 0 10 (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have equation := h.k1 10 (by decide) 1 0 11 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1] at equation

theorem clause115 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.sgn 2 10 = 1) (v2 : P.lt 10 0 2 = false) : False := by
  have rev0 := P.sgn_anti 0 10 (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have rev2 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h.k1 10 (by decide) 1 0 11 2 0 (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex21, rev0, v0, rev1, v1, ← rev2, v2] at equation

theorem rup117 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 4 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 1 5 = -1) : False :=
  let u106 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => clause10 P h rejected v1 v0)
  clause11 P h u106 v2 v1 v3 v0 v4

theorem rup118 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.sgn 1 5 = -1) : False :=
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => rup117 P h rejected v1 v0 v2 v3)
  let u386 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => clause96 P h rejected u394)
  let u106 : P.lt 4 0 1 = true := (boolCases (P.lt 4 0 1)).resolve_right (fun rejected => clause97 P h u386 u394 rejected)
  clause15 P h u106 v0 v1 v2 u394 v3

theorem rup119 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 10 = 1) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = -1) : False :=
  let u322 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => clause8 P h rejected v1 v2)
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => clause4 P h u322 rejected v1)
  clause91 P h v1 u323 v0

theorem rup120 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.sgn 2 10 = 1) : False :=
  let u324 : P.lt 10 0 2 = true := (boolCases (P.lt 10 0 2)).resolve_right (fun rejected => rup119 P h v1 rejected v0)
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => clause92 P h u324 rejected v1)
  let u322 : P.lt 10 0 1 = false := (boolCases (P.lt 10 0 1)).resolve_left (fun rejected => clause9 P h rejected u324 v0)
  clause5 P h u322 u323 u324

end Thrackle.CensusElevenCompact21
