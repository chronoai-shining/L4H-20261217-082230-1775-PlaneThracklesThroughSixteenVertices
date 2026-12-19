import ThrackleFormula.Spec
namespace Thrackle
def nineVertex4 : Inst := ⟨9, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 6)], [(0, [0, 2, 3]), (6, [6, 7, 9])]⟩
private def crossesLegs {G : Inst} (P : Pattern G) (r z w e f : Nat) : Bool :=
  G.indep e f && meetsLeg P r e z f && meetsLeg P r f w e

private def bit (b : Bool) : Int := if b then 1 else 0

private theorem termParity {G : Inst} (P : Pattern G) (r z w e f : Nat)
    (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 1) :
    k2term P r z w e a f b % 2 = bit (crossesLegs P r z w e f) := by
  unfold k2term crossesLegs bit
  split
  · rename_i hc
    have hindep : G.indep e f = true := by simp_all
    have hs : P.sgn e f % 2 = 1 := by
      rcases P.sgn_val e f hindep with hp | hp <;> rw [hp] <;> decide
    rw [Int.mul_emod (a * b), Int.mul_emod a, ha, hb, hs]
    decide
  · rfl

private theorem epsInParity (G : Inst) (e z : Nat) : epsIn G e z % 2 = 1 := by
  unfold epsIn
  split <;> decide

private theorem epsOutParity (G : Inst) (e z : Nat) : epsOut G e z % 2 = 1 := by
  unfold epsOut
  split <;> decide

private theorem bitsParity (a b c d e f : Bool)
    (h : (bit a + bit b + bit c + bit d) % 2 = (bit e - bit f) % 2) :
    (a ^^ b ^^ c ^^ d) = (e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [bit] at h ⊢ <;> omega

private theorem k2Parity {G : Inst} (P : Pattern G) (r z w a b c d : Nat)
    (heq : k2term P r z w a (epsIn G a z) c (epsIn G c w) +
      k2term P r z w a (epsIn G a z) d (epsOut G d w) +
      k2term P r z w b (epsOut G b z) c (epsIn G c w) +
      k2term P r z w b (epsOut G b z) d (epsOut G d w) =
        (if inside P r (a,z) (b,z) (c,w) then 1 else 0) -
        (if inside P r (a,z) (b,z) (d,w) then 1 else 0)) :
    (crossesLegs P r z w a c ^^ crossesLegs P r z w a d ^^
        crossesLegs P r z w b c ^^ crossesLegs P r z w b d) =
      (inside P r (a,z) (b,z) (c,w) ^^ inside P r (a,z) (b,z) (d,w)) := by
  apply bitsParity
  have ac := termParity P r z w a c _ _ (epsInParity G a z) (epsInParity G c w)
  have ad := termParity P r z w a d _ _ (epsInParity G a z) (epsOutParity G d w)
  have bc := termParity P r z w b c _ _ (epsOutParity G b z) (epsInParity G c w)
  have bd := termParity P r z w b d _ _ (epsOutParity G b z) (epsOutParity G d w)
  change _ = ((if inside P r (a,z) (b,z) (c,w) then (1 : Int) else 0) -
    (if inside P r (a,z) (b,z) (d,w) then 1 else 0)) % 2
  omega


set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
set_option linter.unusedSimpArgs false in
theorem nine_vertex_case_4 (P : Pattern nineVertex4) : ¬ Satisfies P := by
  intro h
  have h900 := k2Parity P 9 0 7 0 2 7 8 <|
    h.k2 9 (by decide) 0 7 0 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h917 := k2Parity P 9 1 7 0 1 7 8 <|
    h.k2 9 (by decide) 1 7 0 1 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h921 := k2Parity P 9 2 7 1 2 7 8 <|
    h.k2 9 (by decide) 2 7 1 2 7 8 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have clause0 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause1 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause2 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause3 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause4 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause5 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause6 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause7 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause8 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause9 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause10 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause11 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause12 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause13 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause14 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause15 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause16 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause17 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause18 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause19 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause20 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause21 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause22 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause23 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause24 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause25 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause26 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause27 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause28 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause29 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause30 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause31 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause32 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause33 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause34 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause35 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause36 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause37 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause38 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause39 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause40 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause41 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause42 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause43 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause44 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause45 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 0 2 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 0 2 (by decide) (by decide) (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause46 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause47 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h900
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause48 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause49 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause50 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause51 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause52 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause53 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause54 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause55 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause56 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause57 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause58 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause59 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause60 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause61 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause62 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause63 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause64 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause65 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause66 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause67 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause68 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause69 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause70 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause71 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause72 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause73 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause74 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause75 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause76 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause77 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause78 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause79 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause80 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause81 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause82 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause83 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause84 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause85 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause86 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause87 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause88 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause89 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause90 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause91 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause92 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = false) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause93 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.lt 9 0 1 = true) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have rev6 := P.not_lt 9 0 1 (by decide) (by decide) (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause94 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause95 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) : False := by
    have rev0 := P.not_lt 0 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 9 (by decide)
    have rev5 := P.sgn_anti 1 9 (by decide)
    have equation := h917
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause96 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause97 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause98 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause99 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause100 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause101 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause102 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause103 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause104 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause105 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause106 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause107 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause108 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause109 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause110 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause111 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause112 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause113 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause114 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause115 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause116 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause117 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause118 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause119 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause120 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause121 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause122 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause123 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause124 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause125 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause126 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause127 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause128 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause129 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause130 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause131 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause132 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause133 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause134 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause135 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause136 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause137 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause138 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause139 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause140 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = false) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause141 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) (v6 : P.lt 9 1 2 = true) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have rev6 := P.not_lt 9 1 2 (by decide) (by decide) (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause142 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause143 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    have rev0 := P.not_lt 1 7 9 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 8 9 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 7 9 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 2 8 9 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 1 9 (by decide)
    have rev5 := P.sgn_anti 2 9 (by decide)
    have equation := h921
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, nineVertex4,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  clear h h900 h917 h921
  have clause144 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause96 hp v2 v3 v4 v6 v7
    · exact clause78 v0 v1 hp v2 v5 v6
  have clause145 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause0 hp v0 v2 v3 v4 v6
    · exact clause144 hp v0 v1 v2 v3 v4 v5 v6
  have clause146 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause66 hp v0 v1 v2 v5 v6
    · exact clause36 hp v0 v3 v4 v5 v7
  have clause147 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause145 hp v1 v2 v3 v4 v5 v6
    · exact clause146 hp v0 v1 v2 v3 v4 v5 v6
  have clause148 (v0 : P.lt 1 8 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause96 hp v0 v1 v2 v4 v5
    · exact clause147 hp v0 v1 v2 v3 v4 v5
  have clause149 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause64 v0 v1 hp v2 v5 v6
    · exact clause132 hp v2 v3 v4 v6 v7
  have clause150 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause0 v0 hp v2 v3 v4 v6
    · exact clause149 v0 hp v1 v2 v3 v4 v5 v6
  have clause151 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause148 hp v1 v2 v3 v4 v5
    · exact clause150 v0 hp v1 v2 v3 v4 v5
  have clause152 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause76 v0 hp v1 v2 v5 v6
    · exact clause36 v0 hp v3 v4 v5 v7
  have clause153 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause152 v0 hp v1 v2 v3 v4 v5 v6
    · exact clause132 hp v1 v2 v3 v5 v6
  have clause154 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause151 hp v1 v2 v3 v4 v5
    · exact clause153 hp v0 v1 v2 v3 v4 v5
  have clause155 (v0 : P.lt 2 7 9 = false) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause148 hp v0 v1 v2 v3 v4
    · exact clause154 hp v0 v1 v2 v3 v4
  have clause156 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause114 hp v2 v3 v4 v6 v7
    · exact clause58 v0 v1 hp v2 v5 v6
  have clause157 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause156 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause30 hp v0 v2 v3 v4 v6
  have clause158 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause155 hp v2 v3 v4 v5
    · exact clause157 v0 v1 hp v2 v3 v4 v5
  have clause159 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause48 v0 v1 hp v2 v5 v6
    · exact clause126 hp v2 v3 v4 v6 v7
  have clause160 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause159 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause30 hp v0 v2 v3 v4 v6
  have clause161 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause160 v0 hp v1 v2 v3 v4 v5
    · exact clause158 v0 hp v2 v3 v4 v5
  have clause162 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause155 hp v1 v2 v3 v4
    · exact clause161 v0 hp v1 v2 v3 v4
  have clause163 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause18 hp v0 v3 v4 v5 v7
    · exact clause84 hp v0 v1 v2 v5 v6
  have clause164 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause163 v0 v1 hp v2 v3 v4 v5 v6
    · exact clause114 v1 hp v2 v3 v5 v6
  have clause165 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause162 hp v2 v3 v4 v5
    · exact clause164 hp v0 v1 v2 v3 v4 v5
  have clause166 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause155 hp v1 v2 v3 v4
    · exact clause165 v0 hp v1 v2 v3 v4
  have clause167 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause126 v2 hp v3 v4 v6 v7
    · exact clause94 v0 v1 v2 hp v5 v6
  have clause168 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause18 hp v0 v2 v3 v4 v6
    · exact clause167 hp v0 v1 v2 v3 v4 v5 v6
  have clause169 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 7 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause166 hp v2 v3 v4 v5
    · exact clause168 v0 hp v1 v2 v3 v4 v5
  have clause170 (v0 : P.lt 2 7 9 = true) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause162 hp v1 v2 v3 v4
    · exact clause169 hp v0 v1 v2 v3 v4
  have clause171 (v0 : P.lt 2 8 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause155 hp v0 v1 v2 v3
    · exact clause170 hp v0 v1 v2 v3
  have clause172 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause16 v0 v1 hp v4 v5 v7
    · exact clause142 v2 v3 hp v4 v6 v7
  have clause173 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause171 hp v4 v5 v6
    · exact clause172 v0 v1 v2 v3 hp v4 v5 v6
  have clause174 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause173 hp v0 v1 v2 v3 v4 v5
    · exact clause94 hp v0 v1 v2 v3 v4
  have clause175 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause58 hp v0 v1 v2 v5 v6
    · exact clause28 hp v0 v3 v4 v5 v7
  have clause176 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause175 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause142 v1 v2 hp v3 v5 v6
  have clause177 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause176 hp v0 v1 v2 v3 v4 v5
    · exact clause174 hp v0 v1 v3 v4 v5
  have clause178 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause171 hp v2 v3 v4
    · exact clause177 v0 v1 hp v2 v3 v4
  have clause179 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause112 v2 v3 hp v4 v6 v7
    · exact clause46 v0 v1 hp v4 v5 v7
  have clause180 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause76 v0 hp v1 v2 v4 v5
    · exact clause179 v0 hp v1 v2 v3 v4 v5 v6
  have clause181 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause180 v0 hp v1 v2 v3 v4 v5
    · exact clause178 hp v1 v3 v4 v5
  have clause182 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause171 hp v2 v3 v4
    · exact clause181 v0 v1 hp v2 v3 v4
  have clause183 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause10 v0 hp v3 v4 v5 v7
    · exact clause64 v0 hp v1 v2 v5 v6
  have clause184 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause112 v1 v2 hp v3 v5 v6
    · exact clause183 v0 v1 v2 hp v3 v4 v5 v6
  have clause185 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause184 hp v0 v1 v2 v3 v4 v5
    · exact clause182 hp v1 v3 v4 v5
  have clause186 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause185 hp v0 v1 v2 v3 v4
    · exact clause178 hp v0 v2 v3 v4
  have clause187 (v0 : P.lt 1 8 9 = true) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause171 hp v1 v2 v3
    · exact clause186 v0 hp v1 v2 v3
  have clause188 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause106 hp v2 v3 v4 v6 v7
    · exact clause66 v0 v1 hp v2 v5 v6
  have clause189 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause16 v0 v1 hp v3 v4 v6
    · exact clause188 v0 v1 v2 hp v3 v4 v5 v6
  have clause190 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause189 v0 v1 hp v2 v3 v4 v5
    · exact clause187 hp v3 v4 v5
  have clause191 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause171 hp v2 v3 v4
    · exact clause190 v0 v1 hp v2 v3 v4
  have clause192 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause84 v0 v1 hp v2 v5 v6
    · exact clause124 hp v2 v3 v4 v6 v7
  have clause193 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause192 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause46 v0 v1 hp v3 v4 v6
  have clause194 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause191 hp v0 v3 v4 v5
    · exact clause193 hp v0 v1 v2 v3 v4 v5
  have clause195 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause194 v0 hp v1 v2 v3 v4
    · exact clause187 hp v2 v3 v4
  have clause196 (v0 : P.lt 0 8 9 = true) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause171 hp v1 v2 v3
    · exact clause195 v0 hp v1 v2 v3
  have clause197 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause10 hp v0 v3 v4 v5 v7
    · exact clause78 hp v0 v1 v2 v5 v6
  have clause198 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause124 v1 v2 hp v3 v5 v6
    · exact clause197 v0 v1 v2 hp v3 v4 v5 v6
  have clause199 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause198 hp v0 v1 v2 v3 v4 v5
    · exact clause196 hp v3 v4 v5
  have clause200 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause199 v0 hp v1 v2 v3 v4
    · exact clause187 hp v2 v3 v4
  have clause201 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause171 hp v1 v2 v3
    · exact clause200 v0 hp v1 v2 v3
  have clause202 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause28 v0 v1 hp v4 v5 v7
    · exact clause106 v2 v3 hp v4 v6 v7
  have clause203 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause48 hp v0 v1 v2 v4 v5
    · exact clause202 hp v0 v1 v2 v3 v4 v5 v6
  have clause204 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause203 v0 hp v1 v2 v3 v4 v5
    · exact clause201 hp v3 v4 v5
  have clause205 (v0 : P.lt 1 8 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause204 hp v0 v1 v2 v3 v4
    · exact clause196 hp v2 v3 v4
  have clause206 (v0 : P.lt 2 8 9 = true) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause205 hp v0 v1 v2 v3
    · exact clause187 hp v1 v2 v3
  have clause207 (v0 : P.sgn 0 9 = -1) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause171 hp v0 v1 v2
    · exact clause206 hp v0 v1 v2
  have clause208 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause74 v0 v1 v2 v3 v4 v5 hp
    · exact clause75 v0 v1 v2 v3 v4 v5 hp
  have clause209 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause4 v0 v1 v2 v3 v4 v5 hp
    · exact clause5 v0 v1 v2 v3 v4 v5 hp
  have clause210 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause209 hp v0 v3 v4 v5 v7
    · exact clause208 hp v0 v1 v2 v5 v6
  have clause211 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause96 v1 v2 v3 hp v5 v6
    · exact clause210 v0 v1 v2 v3 hp v4 v5 v6
  have clause212 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause211 v0 v1 v2 v3 hp v4 v5
    · exact clause207 hp v4 v5
  have clause213 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause52 v0 v1 v2 v3 v4 v5 hp
    · exact clause53 v0 v1 v2 v3 v4 v5 hp
  have clause214 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause26 v0 v1 v2 v3 v4 v5 hp
    · exact clause27 v0 v1 v2 v3 v4 v5 hp
  have clause215 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause213 hp v0 v1 v2 v5 v6
    · exact clause214 hp v0 v3 v4 v5 v7
  have clause216 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause215 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause112 v1 v2 v3 hp v5 v6
  have clause217 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause212 v0 v1 hp v2 v4 v5
    · exact clause216 v0 v1 hp v2 v3 v4 v5
  have clause218 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause217 v0 v1 v2 hp v3 v4
    · exact clause207 hp v3 v4
  have clause219 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause82 v0 v1 v2 v3 v4 v5 hp
    · exact clause83 v0 v1 v2 v3 v4 v5 hp
  have clause220 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause26 v0 v1 v2 v3 v4 v5 hp
    · exact clause27 v0 v1 v2 v3 v4 v5 hp
  have clause221 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause220 v0 v1 v4 hp v5 v7
    · exact clause124 v2 v3 v4 hp v6 v7
  have clause222 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause221 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause219 v0 v1 v2 hp v4 v5
  have clause223 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause218 v1 hp v2 v4 v5
    · exact clause222 v0 v1 hp v2 v3 v4 v5
  have clause224 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause223 v0 v1 v2 hp v3 v4
    · exact clause207 hp v3 v4
  have clause225 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause56 v0 v1 v2 v3 v4 v5 hp
    · exact clause57 v0 v1 v2 v3 v4 v5 hp
  have clause226 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause4 v0 v1 v2 v3 v4 v5 hp
    · exact clause5 v0 v1 v2 v3 v4 v5 hp
  have clause227 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause132 v2 v3 v4 hp v6 v7
    · exact clause226 v0 v1 v4 hp v5 v7
  have clause228 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause225 v0 v1 v2 hp v4 v5
    · exact clause227 v0 v1 v2 hp v3 v4 v5 v6
  have clause229 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause228 hp v0 v1 v2 v3 v4 v5
    · exact clause224 hp v0 v2 v4 v5
  have clause230 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause218 v0 hp v1 v3 v4
    · exact clause229 v0 hp v1 v2 v3 v4
  have clause231 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause230 v0 v1 hp v2 v3
    · exact clause207 hp v2 v3
  have clause232 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause70 v0 v1 v2 v3 v4 v5 hp
    · exact clause71 v0 v1 v2 v3 v4 v5 hp
  have clause233 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause14 v0 v1 v2 v3 v4 v5 hp
    · exact clause15 v0 v1 v2 v3 v4 v5 hp
  have clause234 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause233 v0 v1 v4 hp v5 v7
    · exact clause112 v2 v3 v4 hp v6 v7
  have clause235 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause234 v0 v1 hp v2 v3 v4 v5 v6
    · exact clause232 v0 v1 hp v2 v4 v5
  have clause236 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause231 hp v2 v4 v5
    · exact clause235 v0 hp v1 v2 v3 v4 v5
  have clause237 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause236 v0 v1 v2 hp v3 v4
    · exact clause187 v1 hp v3 v4
  have clause238 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause88 v0 v1 v2 v3 v4 v5 hp
    · exact clause89 v0 v1 v2 v3 v4 v5 hp
  have clause239 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause40 v0 v1 v2 v3 v4 v5 hp
    · exact clause41 v0 v1 v2 v3 v4 v5 hp
  have clause240 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause132 v2 v3 v4 hp v6 v7
    · exact clause239 v0 v1 v4 hp v5 v7
  have clause241 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause238 v0 v1 hp v2 v4 v5
    · exact clause240 v0 v1 hp v2 v3 v4 v5 v6
  have clause242 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause237 hp v1 v2 v4 v5
    · exact clause241 hp v0 v1 v2 v3 v4 v5
  have clause243 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause231 hp v1 v3 v4
    · exact clause242 hp v0 v1 v2 v3 v4
  have clause244 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause243 v0 v1 hp v2 v3
    · exact clause207 hp v2 v3
  have clause245 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause92 v0 v1 v2 v3 v4 v5 hp
    · exact clause93 v0 v1 v2 v3 v4 v5 hp
  have clause246 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause40 v0 v1 v2 v3 v4 v5 hp
    · exact clause41 v0 v1 v2 v3 v4 v5 hp
  have clause247 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause96 v2 v3 v4 hp v6 v7
    · exact clause246 v0 v1 v4 hp v5 v7
  have clause248 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause247 v0 v1 hp v2 v3 v4 v5 v6
    · exact clause245 v0 v1 hp v2 v4 v5
  have clause249 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause248 v0 v1 hp v2 v3 v4 v5
    · exact clause244 hp v2 v4 v5
  have clause250 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause231 hp v1 v3 v4
    · exact clause249 v0 hp v1 v2 v3 v4
  have clause251 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause250 v0 v1 hp v2 v3
    · exact clause207 hp v2 v3
  have clause252 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause62 v0 v1 v2 v3 v4 v5 hp
    · exact clause63 v0 v1 v2 v3 v4 v5 hp
  have clause253 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause14 v0 v1 v2 v3 v4 v5 hp
    · exact clause15 v0 v1 v2 v3 v4 v5 hp
  have clause254 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause253 v0 v1 v4 hp v5 v7
    · exact clause124 v2 v3 v4 hp v6 v7
  have clause255 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause252 v0 v1 hp v2 v4 v5
    · exact clause254 v0 v1 hp v2 v3 v4 v5 v6
  have clause256 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause255 hp v0 v1 v2 v3 v4 v5
    · exact clause251 hp v2 v4 v5
  have clause257 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause256 v0 hp v1 v2 v3 v4
    · exact clause244 hp v1 v3 v4
  have clause258 (v0 : P.lt 2 7 9 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause231 hp v0 v2 v3
    · exact clause257 hp v0 v1 v2 v3
  have clause259 (v0 : P.lt 2 7 9 = false) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause258 v0 hp v1 v2
    · exact clause207 hp v1 v2
  have clause260 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause22 v0 v1 v2 v3 v4 v5 hp
    · exact clause23 v0 v1 v2 v3 v4 v5 hp
  have clause261 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause126 v2 v3 v4 hp v6 v7
    · exact clause260 v0 v1 v4 hp v5 v7
  have clause262 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause225 v0 hp v1 v2 v4 v5
    · exact clause261 v0 hp v1 v2 v3 v4 v5 v6
  have clause263 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause259 hp v4 v5
    · exact clause262 v0 v1 v2 hp v3 v4 v5
  have clause264 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause263 v0 v1 v2 hp v3 v4
    · exact clause201 v1 hp v3 v4
  have clause265 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause8 v0 v1 v2 v3 v4 v5 hp
    · exact clause9 v0 v1 v2 v3 v4 v5 hp
  have clause266 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause265 v0 hp v3 v4 v5 v7
    · exact clause252 v0 hp v1 v2 v5 v6
  have clause267 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause266 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause106 v1 v2 v3 hp v5 v6
  have clause268 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause267 v0 hp v1 v2 v3 v4 v5
    · exact clause264 v0 hp v1 v4 v5
  have clause269 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause259 hp v3 v4
    · exact clause268 v0 v1 hp v2 v3 v4
  have clause270 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause269 v0 v1 hp v2 v3
    · exact clause207 hp v2 v3
  have clause271 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause34 v0 v1 v2 v3 v4 v5 hp
    · exact clause35 v0 v1 v2 v3 v4 v5 hp
  have clause272 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause126 v2 v3 v4 hp v6 v7
    · exact clause271 v0 v1 v4 hp v5 v7
  have clause273 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause208 v0 v1 hp v2 v4 v5
    · exact clause272 v0 v1 hp v2 v3 v4 v5 v6
  have clause274 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause270 hp v1 v4 v5
    · exact clause273 hp v0 v1 v2 v3 v4 v5
  have clause275 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause259 hp v3 v4
    · exact clause274 v0 v1 hp v2 v3 v4
  have clause276 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause275 v0 v1 hp v2 v3
    · exact clause207 hp v2 v3
  have clause277 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause44 v0 v1 v2 v3 v4 v5 hp
    · exact clause45 v0 v1 v2 v3 v4 v5 hp
  have clause278 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause277 v0 v1 v4 hp v5 v7
    · exact clause106 v2 v3 v4 hp v6 v7
  have clause279 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause278 v0 v1 hp v2 v3 v4 v5 v6
    · exact clause245 v0 v1 hp v2 v4 v5
  have clause280 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause276 hp v1 v4 v5
    · exact clause279 v0 hp v1 v2 v3 v4 v5
  have clause281 (v0 : P.lt 1 8 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause270 hp v0 v3 v4
    · exact clause280 hp v0 v1 v2 v3 v4
  have clause282 (v0 : P.lt 1 8 9 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause259 hp v2 v3
    · exact clause281 v0 hp v1 v2 v3
  have clause283 (v0 : P.lt 1 8 9 = false) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause282 v0 hp v1 v2
    · exact clause207 hp v1 v2
  have clause284 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause22 v0 v1 v2 v3 v4 v5 hp
    · exact clause23 v0 v1 v2 v3 v4 v5 hp
  have clause285 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause284 hp v0 v3 v4 v5 v7
    · exact clause238 hp v0 v1 v2 v5 v6
  have clause286 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause114 v1 v2 v3 hp v5 v6
    · exact clause285 v0 v1 v2 v3 hp v4 v5 v6
  have clause287 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause283 hp v4 v5
    · exact clause286 v0 v1 hp v2 v3 v4 v5
  have clause288 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause259 hp v3 v4
    · exact clause287 v0 v1 hp v2 v3 v4
  have clause289 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause288 v0 v1 hp v2 v3
    · exact clause207 hp v2 v3
  have clause290 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause34 v0 v1 v2 v3 v4 v5 hp
    · exact clause35 v0 v1 v2 v3 v4 v5 hp
  have clause291 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause213 hp v0 v1 v2 v5 v6
    · exact clause290 hp v0 v3 v4 v5 v7
  have clause292 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause114 v1 v2 v3 hp v5 v6
    · exact clause291 v0 v1 v2 v3 hp v4 v5 v6
  have clause293 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause292 hp v0 v1 v2 v3 v4 v5
    · exact clause289 hp v0 v4 v5
  have clause294 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause283 hp v3 v4
    · exact clause293 v0 hp v1 v2 v3 v4
  have clause295 (v0 : P.lt 1 7 9 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause259 hp v2 v3
    · exact clause294 v0 hp v1 v2 v3
  have clause296 (v0 : P.lt 1 7 9 = false) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause295 v0 hp v1 v2
    · exact clause207 hp v1 v2
  have clause297 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause44 v0 v1 v2 v3 v4 v5 hp
    · exact clause45 v0 v1 v2 v3 v4 v5 hp
  have clause298 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause219 v0 hp v1 v2 v5 v6
    · exact clause297 v0 hp v3 v4 v5 v7
  have clause299 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause298 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause142 v1 v2 v3 hp v5 v6
  have clause300 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause296 hp v4 v5
    · exact clause299 v0 hp v1 v2 v3 v4 v5
  have clause301 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause283 hp v3 v4
    · exact clause300 v0 hp v1 v2 v3 v4
  have clause302 (v0 : P.lt 0 7 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause259 hp v2 v3
    · exact clause301 v0 hp v1 v2 v3
  have clause303 (v0 : P.lt 0 7 9 = true) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause302 v0 hp v1 v2
    · exact clause207 hp v1 v2
  have clause304 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause8 v0 v1 v2 v3 v4 v5 hp
    · exact clause9 v0 v1 v2 v3 v4 v5 hp
  have clause305 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause304 v0 hp v3 v4 v5 v7
    · exact clause232 v0 hp v1 v2 v5 v6
  have clause306 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause305 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause142 v1 v2 v3 hp v5 v6
  have clause307 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause306 hp v0 v1 v2 v3 v4 v5
    · exact clause303 hp v4 v5
  have clause308 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause296 hp v3 v4
    · exact clause307 hp v0 v1 v2 v3 v4
  have clause309 (v0 : P.lt 2 7 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause283 hp v2 v3
    · exact clause308 hp v0 v1 v2 v3
  have clause310 (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause259 hp v1 v2
    · exact clause309 hp v0 v1 v2
  have clause311 (v0 : P.sgn 1 9 = -1) (v1 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause310 hp v0 v1
    · exact clause207 hp v0 v1
  have clause312 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause140 v0 v1 v2 v3 v4 v5 hp
    · exact clause141 v0 v1 v2 v3 v4 v5 hp
  have clause313 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause312 v2 v3 v4 hp v6 v7
    · exact clause10 v0 v1 v4 hp v5 v7
  have clause314 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause59 v0 v1 v2 v3 hp v5
    · exact clause313 v0 v1 v2 v3 v4 hp v5 v6
  have clause315 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause314 v0 v1 v2 v3 v4 hp v5
    · exact clause311 hp v5
  have clause316 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause136 v0 v1 v2 v3 v4 v5 hp
    · exact clause137 v0 v1 v2 v3 v4 v5 hp
  have clause317 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause0 v0 v1 v4 hp v5 v7
    · exact clause316 v2 v3 v4 hp v6 v7
  have clause318 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause59 v0 v1 v2 v3 hp v5
    · exact clause317 v0 v1 v2 v3 v4 hp v5 v6
  have clause319 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause318 v0 v1 v2 v3 hp v4 v5
    · exact clause315 v0 v1 v2 v3 hp v5
  have clause320 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause319 v0 v1 v2 v3 hp v4
    · exact clause311 hp v4
  have clause321 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause54 v0 v1 v2 v3 v4 v5 hp
    · exact clause55 v0 v1 v2 v3 v4 v5 hp
  have clause322 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause4 v0 v1 v2 v3 v4 v5 hp
    · exact clause5 v0 v1 v2 v3 v4 v5 hp
  have clause323 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause130 v0 v1 v2 v3 v4 v5 hp
    · exact clause131 v0 v1 v2 v3 v4 v5 hp
  have clause324 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause322 v0 v1 hp v4 v5 v7
    · exact clause323 v2 v3 hp v4 v6 v7
  have clause325 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause324 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause321 v0 v1 v2 v3 hp v5
  have clause326 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause325 v0 v1 v2 hp v3 v4 v5
    · exact clause320 v0 v1 v2 hp v5
  have clause327 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause326 v0 v1 v2 v3 hp v4
    · exact clause311 hp v4
  have clause328 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause8 v0 v1 v2 v3 v4 v5 hp
    · exact clause9 v0 v1 v2 v3 v4 v5 hp
  have clause329 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause122 v0 v1 v2 v3 v4 v5 hp
    · exact clause123 v0 v1 v2 v3 v4 v5 hp
  have clause330 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause329 v2 v3 hp v4 v6 v7
    · exact clause328 v0 v1 hp v4 v5 v7
  have clause331 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause330 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause321 v0 v1 v2 v3 hp v5
  have clause332 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause331 v0 v1 v2 v3 hp v4 v5
    · exact clause327 v0 v1 v2 hp v5
  have clause333 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause332 v0 v1 v2 hp v3 v4
    · exact clause320 v0 v1 v2 hp v4
  have clause334 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause333 v0 v1 v2 hp v3
    · exact clause311 hp v3
  have clause335 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause26 v0 v1 v2 v3 v4 v5 hp
    · exact clause27 v0 v1 v2 v3 v4 v5 hp
  have clause336 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause136 v0 v1 v2 v3 v4 v5 hp
    · exact clause137 v0 v1 v2 v3 v4 v5 hp
  have clause337 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause335 v0 v1 v4 hp v5 v7
    · exact clause336 v2 v3 v4 hp v6 v7
  have clause338 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause79 v0 v1 v2 hp v4 v5
    · exact clause337 v0 v1 v2 hp v3 v4 v5 v6
  have clause339 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause334 hp v0 v1 v5
    · exact clause338 hp v0 v1 v2 v3 v4 v5
  have clause340 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause339 v0 v1 v2 v3 hp v4
    · exact clause311 hp v4
  have clause341 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause34 v0 v1 v2 v3 v4 v5 hp
    · exact clause35 v0 v1 v2 v3 v4 v5 hp
  have clause342 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause140 v0 v1 v2 v3 v4 v5 hp
    · exact clause141 v0 v1 v2 v3 v4 v5 hp
  have clause343 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause342 v2 v3 v4 hp v6 v7
    · exact clause341 v0 v1 v4 hp v5 v7
  have clause344 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause79 v0 v1 v2 hp v4 v5
    · exact clause343 v0 v1 v2 hp v3 v4 v5 v6
  have clause345 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause340 v1 v2 hp v3 v5
    · exact clause344 v0 v1 v2 hp v3 v4 v5
  have clause346 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause334 hp v0 v1 v4
    · exact clause345 hp v0 v1 v2 v3 v4
  have clause347 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause346 v0 v1 v2 hp v3
    · exact clause311 hp v3
  have clause348 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause80 v0 v1 v2 v3 v4 v5 hp
    · exact clause81 v0 v1 v2 v3 v4 v5 hp
  have clause349 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause122 v0 v1 v2 v3 v4 v5 hp
    · exact clause123 v0 v1 v2 v3 v4 v5 hp
  have clause350 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause349 v2 hp v3 v4 v6 v7
    · exact clause348 v0 v1 v2 hp v5 v6
  have clause351 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause350 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause28 v0 v1 v3 hp v4 v6
  have clause352 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause347 v1 v2 hp v5
    · exact clause351 v0 v1 v2 v3 hp v4 v5
  have clause353 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause334 hp v0 v1 v4
    · exact clause352 hp v0 v1 v2 v3 v4
  have clause354 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause353 v0 v1 v2 hp v3
    · exact clause311 hp v3
  have clause355 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause130 v0 v1 v2 v3 v4 v5 hp
    · exact clause131 v0 v1 v2 v3 v4 v5 hp
  have clause356 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause30 v0 v1 v4 hp v5 v7
    · exact clause355 v2 v3 v4 hp v6 v7
  have clause357 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause356 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause348 v0 v1 v2 hp v4 v5
  have clause358 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause354 v1 v2 hp v5
    · exact clause357 v0 v1 v2 hp v3 v4 v5
  have clause359 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause347 v1 v2 hp v4
    · exact clause358 v0 v1 v2 hp v3 v4
  have clause360 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause334 hp v0 v1 v3
    · exact clause359 hp v0 v1 v2 v3
  have clause361 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause360 v0 v1 hp v2
    · exact clause311 hp v2
  have clause362 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause72 v0 v1 v2 v3 v4 v5 hp
    · exact clause73 v0 v1 v2 v3 v4 v5 hp
  have clause363 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause118 v0 v1 v2 v3 v4 v5 hp
    · exact clause119 v0 v1 v2 v3 v4 v5 hp
  have clause364 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause362 v0 v1 v2 hp v5 v6
    · exact clause363 v2 hp v3 v4 v6 v7
  have clause365 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause30 v0 v1 v3 hp v4 v6
    · exact clause364 v0 v1 v2 v3 hp v4 v5 v6
  have clause366 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause365 v0 v1 hp v2 v3 v4 v5
    · exact clause361 v1 hp v5
  have clause367 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause366 v0 v1 v2 v3 hp v4
    · exact clause311 hp v4
  have clause368 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause110 v0 v1 v2 v3 v4 v5 hp
    · exact clause111 v0 v1 v2 v3 v4 v5 hp
  have clause369 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause368 v2 v3 v4 hp v6 v7
    · exact clause28 v0 v1 v4 hp v5 v7
  have clause370 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause362 v0 v1 v2 hp v4 v5
    · exact clause369 v0 v1 v2 hp v3 v4 v5 v6
  have clause371 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause370 v0 v1 v2 hp v3 v4 v5
    · exact clause367 v0 v1 hp v3 v5
  have clause372 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause371 v0 v1 hp v2 v3 v4
    · exact clause361 v1 hp v4
  have clause373 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause372 v0 v1 v2 hp v3
    · exact clause207 v2 hp v3
  have clause374 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause104 v0 v1 v2 v3 v4 v5 hp
    · exact clause105 v0 v1 v2 v3 v4 v5 hp
  have clause375 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause335 v0 v1 hp v4 v5 v7
    · exact clause374 v2 v3 hp v4 v6 v7
  have clause376 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause375 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause77 v0 v1 v2 hp v4 v5
  have clause377 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause376 v0 v1 v2 v3 hp v4 v5
    · exact clause373 v0 v1 hp v5
  have clause378 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause377 v0 v1 hp v2 v3 v4
    · exact clause361 v1 hp v4
  have clause379 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause378 v0 v1 v2 hp v3
    · exact clause311 hp v3
  have clause380 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause100 v0 v1 v2 v3 v4 v5 hp
    · exact clause101 v0 v1 v2 v3 v4 v5 hp
  have clause381 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause380 v2 v3 hp v4 v6 v7
    · exact clause341 v0 v1 hp v4 v5 v7
  have clause382 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause381 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause77 v0 v1 v2 hp v4 v5
  have clause383 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause379 v0 v1 hp v5
    · exact clause382 v0 v1 v2 hp v3 v4 v5
  have clause384 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause383 v0 v1 v2 hp v3 v4
    · exact clause373 v0 v1 hp v4
  have clause385 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause384 v0 v1 hp v2 v3
    · exact clause361 v1 hp v3
  have clause386 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause385 v0 v1 hp v2
    · exact clause311 hp v2
  have clause387 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause110 v0 v1 v2 v3 v4 v5 hp
    · exact clause111 v0 v1 v2 v3 v4 v5 hp
  have clause388 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause387 v2 v3 v4 hp v6 v7
    · exact clause322 v0 v1 v4 hp v5 v7
  have clause389 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause49 v0 v1 v2 hp v4 v5
    · exact clause388 v0 v1 v2 hp v3 v4 v5 v6
  have clause390 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause389 hp v0 v1 v2 v3 v4 v5
    · exact clause386 hp v0 v5
  have clause391 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause390 v0 hp v1 v2 v3 v4
    · exact clause347 v0 hp v2 v4
  have clause392 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause391 v0 v1 v2 hp v3
    · exact clause311 hp v3
  have clause393 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause118 v0 v1 v2 v3 v4 v5 hp
    · exact clause119 v0 v1 v2 v3 v4 v5 hp
  have clause394 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause328 v0 v1 v4 hp v5 v7
    · exact clause393 v2 v3 v4 hp v6 v7
  have clause395 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause49 v0 v1 v2 hp v4 v5
    · exact clause394 v0 v1 v2 hp v3 v4 v5 v6
  have clause396 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause392 v1 hp v3 v5
    · exact clause395 v0 v1 v2 hp v3 v4 v5
  have clause397 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause396 hp v0 v1 v2 v3 v4
    · exact clause386 hp v0 v4
  have clause398 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause397 v0 hp v1 v2 v3
    · exact clause347 v0 hp v1 v3
  have clause399 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause398 v0 v1 hp v2
    · exact clause311 hp v2
  have clause400 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause50 v0 v1 v2 v3 v4 v5 hp
    · exact clause51 v0 v1 v2 v3 v4 v5 hp
  have clause401 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause100 v0 v1 v2 v3 v4 v5 hp
    · exact clause101 v0 v1 v2 v3 v4 v5 hp
  have clause402 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause401 v2 hp v3 v4 v6 v7
    · exact clause400 v0 v1 v2 hp v5 v6
  have clause403 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause402 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause10 v0 v1 hp v3 v4 v6
  have clause404 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause399 v1 hp v5
    · exact clause403 v0 v1 v2 v3 hp v4 v5
  have clause405 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause404 hp v0 v1 v2 v3 v4
    · exact clause386 hp v0 v4
  have clause406 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause405 v0 hp v1 v2 v3
    · exact clause361 v0 hp v3
  have clause407 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause406 v0 v1 hp v2
    · exact clause311 hp v2
  have clause408 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause104 v0 v1 v2 v3 v4 v5 hp
    · exact clause105 v0 v1 v2 v3 v4 v5 hp
  have clause409 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause0 v0 v1 hp v4 v5 v7
    · exact clause408 v2 v3 hp v4 v6 v7
  have clause410 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause409 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause400 v0 v1 v2 hp v4 v5
  have clause411 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause410 v0 v1 v2 hp v3 v4 v5
    · exact clause407 v1 hp v5
  have clause412 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause399 v1 hp v4
    · exact clause411 v0 v1 v2 hp v3 v4
  have clause413 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause412 hp v0 v1 v2 v3
    · exact clause386 hp v0 v3
  have clause414 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 1 9 = 1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause413 v0 hp v1 v2
    · exact clause361 v0 hp v2
  have clause415 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause414 v0 hp v1
    · exact clause311 hp v1
  have clause416 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause60 v0 v1 v2 v3 v4 v5 hp
    · exact clause61 v0 v1 v2 v3 v4 v5 hp
  have clause417 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause118 v0 v1 v2 v3 v4 v5 hp
    · exact clause119 v0 v1 v2 v3 v4 v5 hp
  have clause418 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause416 v0 v1 v2 hp v5 v6
    · exact clause417 v2 hp v3 v4 v6 v7
  have clause419 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause18 v0 v1 v3 hp v4 v6
    · exact clause418 v0 v1 v2 v3 hp v4 v5 v6
  have clause420 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v5
    · exact clause419 v0 hp v1 v2 v3 v4 v5
  have clause421 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause420 v0 v1 v2 v3 hp v4
    · exact clause311 hp v4
  have clause422 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause110 v0 v1 v2 v3 v4 v5 hp
    · exact clause111 v0 v1 v2 v3 v4 v5 hp
  have clause423 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause422 v2 v3 v4 hp v6 v7
    · exact clause16 v0 v1 v4 hp v5 v7
  have clause424 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause416 v0 v1 v2 hp v4 v5
    · exact clause423 v0 v1 v2 hp v3 v4 v5 v6
  have clause425 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause424 v0 v1 v2 hp v3 v4 v5
    · exact clause421 v0 v2 hp v3 v5
  have clause426 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v4
    · exact clause425 v0 hp v1 v2 v3 v4
  have clause427 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause426 v0 v1 v2 hp v3
    · exact clause207 v2 hp v3
  have clause428 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause68 v0 v1 v2 v3 v4 v5 hp
    · exact clause69 v0 v1 v2 v3 v4 v5 hp
  have clause429 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause122 v0 v1 v2 v3 v4 v5 hp
    · exact clause123 v0 v1 v2 v3 v4 v5 hp
  have clause430 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause429 v2 hp v3 v4 v6 v7
    · exact clause428 v0 v1 v2 hp v5 v6
  have clause431 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause430 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause18 v0 v1 hp v3 v4 v6
  have clause432 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause427 v0 hp v3 v5
    · exact clause431 v0 v1 hp v2 v3 v4 v5
  have clause433 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v4
    · exact clause432 v0 hp v1 v2 v3 v4
  have clause434 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause433 v0 v1 v2 hp v3
    · exact clause207 v2 hp v3
  have clause435 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause130 v0 v1 v2 v3 v4 v5 hp
    · exact clause131 v0 v1 v2 v3 v4 v5 hp
  have clause436 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause16 v0 v1 hp v4 v5 v7
    · exact clause435 v2 v3 hp v4 v6 v7
  have clause437 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause436 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause428 v0 v1 v2 hp v4 v5
  have clause438 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause434 v0 hp v3 v5
    · exact clause437 v0 v1 v2 hp v3 v4 v5
  have clause439 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause427 v0 hp v2 v4
    · exact clause438 v0 v1 hp v2 v3 v4
  have clause440 (v0 : P.lt 0 7 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v3
    · exact clause439 v0 hp v1 v2 v3
  have clause441 (v0 : P.lt 0 7 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause440 v0 v1 hp v2
    · exact clause207 v1 hp v2
  have clause442 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause22 v0 v1 v2 v3 v4 v5 hp
    · exact clause23 v0 v1 v2 v3 v4 v5 hp
  have clause443 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause442 v0 v1 v2 v3 hp v4
    · exact clause441 v0 hp v4
  have clause444 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause407 hp v2 v3
    · exact clause443 v0 hp v1 v2 v3
  have clause445 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause136 v0 v1 v2 v3 v4 v5 hp
    · exact clause137 v0 v1 v2 v3 v4 v5 hp
  have clause446 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause67 v0 v1 v2 hp v5 v6
    · exact clause445 v2 hp v3 v4 v6 v7
  have clause447 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause446 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause444 v0 hp v3 v6
  have clause448 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause447 v0 v1 v2 v3 hp v4 v5
    · exact clause441 v0 hp v5
  have clause449 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v4
    · exact clause448 v0 hp v1 v2 v3 v4
  have clause450 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause449 v0 v1 v2 hp v3
    · exact clause311 hp v3
  have clause451 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause14 v0 v1 v2 v3 v4 v5 hp
    · exact clause15 v0 v1 v2 v3 v4 v5 hp
  have clause452 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause451 v0 v1 v2 v3 hp v4
    · exact clause441 v0 hp v4
  have clause453 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v3
    · exact clause452 v0 hp v1 v2 v3
  have clause454 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause140 v0 v1 v2 v3 v4 v5 hp
    · exact clause141 v0 v1 v2 v3 v4 v5 hp
  have clause455 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause453 v0 hp v3 v5
    · exact clause454 v1 v2 hp v3 v4 v5
  have clause456 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause67 v0 v1 v2 hp v4 v5
    · exact clause455 v0 v2 hp v3 v5 v6
  have clause457 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause456 v0 v1 v2 hp v3 v4 v5
    · exact clause450 v0 v2 hp v5
  have clause458 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause457 v0 v1 v2 hp v3 v4
    · exact clause441 v0 hp v4
  have clause459 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v3
    · exact clause458 v0 hp v1 v2 v3
  have clause460 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause459 v0 v1 hp v2
    · exact clause311 hp v2
  have clause461 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause104 v0 v1 v2 v3 v4 v5 hp
    · exact clause105 v0 v1 v2 v3 v4 v5 hp
  have clause462 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause461 v2 hp v3 v4 v6 v7
    · exact clause65 v0 v1 v2 hp v5 v6
  have clause463 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause462 v0 v1 hp v2 v3 v4 v5 v6
    · exact clause460 v0 hp v6
  have clause464 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause463 v0 v1 v2 hp v3 v4 v5
    · exact clause444 v0 v2 hp v5
  have clause465 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause464 v0 v1 v2 hp v3 v4
    · exact clause441 v0 hp v4
  have clause466 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v3
    · exact clause465 v0 hp v1 v2 v3
  have clause467 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause466 v0 v1 hp v2
    · exact clause311 hp v2
  have clause468 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause100 v0 v1 v2 v3 v4 v5 hp
    · exact clause101 v0 v1 v2 v3 v4 v5 hp
  have clause469 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause453 v0 v3 hp v5
    · exact clause468 v1 v2 v3 hp v4 v5
  have clause470 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause469 v0 v2 hp v3 v5 v6
    · exact clause65 v0 v1 v2 hp v4 v5
  have clause471 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause470 v0 v1 v2 hp v3 v4 v5
    · exact clause467 v0 hp v5
  have clause472 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause471 v0 v1 hp v2 v3 v4
    · exact clause460 v0 hp v4
  have clause473 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause472 v0 v1 hp v2 v3
    · exact clause441 v0 hp v3
  have clause474 (v0 : P.lt 0 7 9 = false) (v1 : P.sgn 1 9 = 1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v2
    · exact clause473 v0 hp v1 v2
  have clause475 (v0 : P.lt 0 7 9 = false) (v1 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause474 v0 hp v1
    · exact clause311 hp v1
  have clause476 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause100 v0 v1 v2 v3 v4 v5 hp
    · exact clause101 v0 v1 v2 v3 v4 v5 hp
  have clause477 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause476 v0 v1 v2 v3 hp v4
    · exact clause311 hp v4
  have clause478 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause86 v0 v1 v2 v3 v4 v5 hp
    · exact clause87 v0 v1 v2 v3 v4 v5 hp
  have clause479 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause40 v0 v1 v2 v3 v4 v5 hp
    · exact clause41 v0 v1 v2 v3 v4 v5 hp
  have clause480 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause475 hp v4
    · exact clause479 hp v0 v1 v2 v3 v4
  have clause481 (v0 : P.lt 2 7 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause399 hp v2 v3
    · exact clause480 hp v0 v1 v2 v3
  have clause482 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.lt 2 8 9 = true) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause481 v4 v5 hp v7
    · exact clause478 v0 v1 v2 v3 hp v6
  have clause483 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause477 v2 hp v3 v4 v6
    · exact clause482 v0 v1 v2 hp v3 v4 v5 v6
  have clause484 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause475 hp v5
    · exact clause483 hp v0 v1 v2 v3 v4 v5
  have clause485 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v4
    · exact clause484 hp v0 v1 v2 v3 v4
  have clause486 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause485 v0 v1 v2 hp v3
    · exact clause311 hp v3
  have clause487 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause136 v0 v1 v2 v3 v4 v5 hp
    · exact clause137 v0 v1 v2 v3 v4 v5 hp
  have clause488 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause486 hp v1 v2 v4
    · exact clause487 hp v0 v1 v2 v3 v4
  have clause489 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause488 v0 v1 v2 hp v3
    · exact clause311 hp v3
  have clause490 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause90 v0 v1 v2 v3 v4 v5 hp
    · exact clause91 v0 v1 v2 v3 v4 v5 hp
  have clause491 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause490 v0 v1 v2 hp v5 v6
    · exact clause489 hp v3 v4 v7
  have clause492 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause486 hp v2 v3 v6
    · exact clause491 v0 v1 hp v2 v3 v4 v5 v6
  have clause493 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause481 v2 v3 hp v5
    · exact clause492 v0 v1 v2 v3 hp v4 v5
  have clause494 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause475 hp v4
    · exact clause493 hp v0 v1 v2 v3 v4
  have clause495 (v0 : P.lt 2 7 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v3
    · exact clause494 hp v0 v1 v2 v3
  have clause496 (v0 : P.lt 2 7 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause495 v0 v1 hp v2
    · exact clause311 hp v2
  have clause497 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause130 v0 v1 v2 v3 v4 v5 hp
    · exact clause131 v0 v1 v2 v3 v4 v5 hp
  have clause498 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause497 v2 hp v3 v4 v6 v7
    · exact clause95 v0 v1 v2 hp v5 v6
  have clause499 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause498 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause46 v0 v1 v3 v4 hp v6
  have clause500 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause496 hp v3 v5
    · exact clause499 v0 v1 v2 hp v3 v4 v5
  have clause501 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause460 hp v1 v4
    · exact clause500 hp v0 v1 v2 v3 v4
  have clause502 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause361 hp v0 v3
    · exact clause501 hp v0 v1 v2 v3
  have clause503 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause502 v0 v1 hp v2
    · exact clause311 hp v2
  have clause504 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause118 v0 v1 v2 v3 v4 v5 hp
    · exact clause119 v0 v1 v2 v3 v4 v5 hp
  have clause505 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause85 v0 v1 v2 hp v5 v6
    · exact clause504 v2 hp v3 v4 v6 v7
  have clause506 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause505 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause46 v0 v1 v3 v4 hp v6
  have clause507 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause506 v0 v1 hp v2 v3 v4 v5
    · exact clause503 hp v3 v5
  have clause508 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause496 hp v2 v4
    · exact clause507 v0 v1 hp v2 v3 v4
  have clause509 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause475 hp v3
    · exact clause508 hp v0 v1 v2 v3
  have clause510 (v0 : P.lt 2 8 9 = true) (v1 : P.sgn 1 9 = 1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v2
    · exact clause509 hp v0 v1 v2
  have clause511 (v0 : P.lt 2 8 9 = true) (v1 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause510 v0 hp v1
    · exact clause311 hp v1
  have clause512 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause44 v0 v1 v2 v3 v4 v5 hp
    · exact clause45 v0 v1 v2 v3 v4 v5 hp
  have clause513 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause512 v0 v1 v2 hp v3 v4
    · exact clause511 hp v4
  have clause514 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause467 hp v1 v3
    · exact clause513 hp v0 v1 v2 v3
  have clause515 (v0 : P.lt 2 7 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause399 hp v1 v2
    · exact clause514 hp v0 v1 v2
  have clause516 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause104 v0 v1 v2 v3 v4 v5 hp
    · exact clause105 v0 v1 v2 v3 v4 v5 hp
  have clause517 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause516 v2 hp v3 v4 v6 v7
    · exact clause478 v0 v1 v2 hp v5 v6
  have clause518 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause515 v3 hp v6
    · exact clause517 v0 v1 v2 v3 v4 hp v5 v6
  have clause519 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause518 v0 v1 v2 v3 hp v4 v5
    · exact clause511 hp v5
  have clause520 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause467 hp v2 v4
    · exact clause519 hp v0 v1 v2 v3 v4
  have clause521 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v3
    · exact clause520 hp v0 v1 v2 v3
  have clause522 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause521 v0 v1 hp v2
    · exact clause311 hp v2
  have clause523 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) : False := by
    cases hp : P.lt 9 0 1
    · exact clause90 v0 v1 v2 v3 v4 v5 hp
    · exact clause91 v0 v1 v2 v3 v4 v5 hp
  have clause524 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause140 v0 v1 v2 v3 v4 v5 hp
    · exact clause141 v0 v1 v2 v3 v4 v5 hp
  have clause525 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause523 v0 v1 v2 hp v5 v6
    · exact clause524 v2 hp v3 v4 v6 v7
  have clause526 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause522 hp v2 v6
    · exact clause525 v0 v1 hp v2 v3 v4 v5 v6
  have clause527 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause515 v2 hp v5
    · exact clause526 v0 v1 v2 v3 hp v4 v5
  have clause528 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause527 v0 v1 v2 hp v3 v4
    · exact clause511 hp v4
  have clause529 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause467 hp v1 v3
    · exact clause528 hp v0 v1 v2 v3
  have clause530 (v0 : P.lt 2 7 9 = true) (v1 : P.sgn 1 9 = 1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v2
    · exact clause529 hp v0 v1 v2
  have clause531 (v0 : P.lt 2 7 9 = true) (v1 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause530 v0 hp v1
    · exact clause311 hp v1
  have clause532 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause122 v0 v1 v2 v3 v4 v5 hp
    · exact clause123 v0 v1 v2 v3 v4 v5 hp
  have clause533 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause532 v2 hp v3 v4 v6 v7
    · exact clause95 v0 v1 v2 hp v5 v6
  have clause534 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause533 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause36 v0 v1 v3 v4 hp v6
  have clause535 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause534 v0 v1 v2 hp v3 v4 v5
    · exact clause531 hp v5
  have clause536 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause535 v0 v1 v2 hp v3 v4
    · exact clause511 hp v4
  have clause537 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause475 hp v3
    · exact clause536 hp v0 v1 v2 v3
  have clause538 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 1 9 = 1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v2
    · exact clause537 hp v0 v1 v2
  have clause539 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause538 v0 hp v1
    · exact clause311 hp v1
  have clause540 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause110 v0 v1 v2 v3 v4 v5 hp
    · exact clause111 v0 v1 v2 v3 v4 v5 hp
  have clause541 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause85 v0 v1 v2 hp v5 v6
    · exact clause540 v2 hp v3 v4 v6 v7
  have clause542 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause541 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause36 v0 v1 v3 v4 hp v6
  have clause543 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause542 v0 v1 hp v2 v3 v4 v5
    · exact clause539 hp v5
  have clause544 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause543 v0 v1 hp v2 v3 v4
    · exact clause531 hp v4
  have clause545 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause544 v0 v1 hp v2 v3
    · exact clause511 hp v3
  have clause546 (v0 : P.lt 0 8 9 = true) (v1 : P.sgn 1 9 = 1) (v2 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause475 hp v2
    · exact clause545 hp v0 v1 v2
  have clause547 (v0 : P.sgn 1 9 = 1) (v1 : P.sgn 2 9 = -1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause415 hp v1
    · exact clause546 hp v0 v1
  have clause548 (v0 : P.sgn 2 9 = -1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause547 hp v0
    · exact clause311 hp v0
  have clause549 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause37 v0 v1 v4 hp v5 v7
    · exact clause113 v2 v3 v4 hp v6 v7
  have clause550 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause549 v0 v1 v2 v3 v4 v5 hp v6
    · exact clause238 v0 v1 v2 v3 v5 hp
  have clause551 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause550 v0 v1 v2 v3 v4 v5 hp
    · exact clause548 hp
  have clause552 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause115 v2 v3 v4 hp v6 v7
    · exact clause47 v0 v1 v4 hp v5 v7
  have clause553 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause551 v0 v1 v2 v3 hp v4
    · exact clause552 v0 v1 v2 v3 hp v4 v5 v6
  have clause554 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause553 v0 v1 v2 v3 v4 hp v5
    · exact clause238 v0 v1 v2 v3 v4 hp
  have clause555 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause554 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause556 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause102 v0 v1 v2 v3 v4 v5 hp
    · exact clause103 v0 v1 v2 v3 v4 v5 hp
  have clause557 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.lt 2 8 9 = false) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause85 v0 v1 v2 v3 v6 hp
    · exact clause556 v2 v3 v4 v5 hp v7
  have clause558 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause37 v0 v1 hp v4 v5 v6
    · exact clause557 v0 v1 v2 v3 hp v4 v5 v6
  have clause559 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause558 v0 v1 v2 hp v3 v4 v5
    · exact clause555 v0 v1 v2 hp v4
  have clause560 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause559 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause561 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause98 v0 v1 v2 v3 v4 v5 hp
    · exact clause99 v0 v1 v2 v3 v4 v5 hp
  have clause562 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause561 v2 v3 hp v4 v6 v7
    · exact clause47 v0 v1 hp v4 v5 v7
  have clause563 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause85 v0 v1 v2 v3 v5 hp
    · exact clause562 v0 v1 v2 v3 v4 v5 hp v6
  have clause564 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause560 v0 v1 v2 hp v4
    · exact clause563 v0 v1 v2 v3 hp v4 v5
  have clause565 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause564 v0 v1 v2 hp v3 v4
    · exact clause555 v0 v1 v2 hp v3
  have clause566 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause565 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause567 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause134 v0 v1 v2 v3 v4 v5 hp
    · exact clause135 v0 v1 v2 v3 v4 v5 hp
  have clause568 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause245 v0 v1 v2 hp v5 v6
    · exact clause567 v2 hp v3 v4 v6 v7
  have clause569 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause568 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause47 v0 v1 hp v3 v4 v6
  have clause570 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause566 v0 v1 hp v3
    · exact clause569 v0 v1 hp v2 v3 v4 v5
  have clause571 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause570 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause572 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause138 v0 v1 v2 v3 v4 v5 hp
    · exact clause139 v0 v1 v2 v3 v4 v5 hp
  have clause573 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause37 v0 v1 hp v4 v5 v7
    · exact clause572 v2 v3 hp v4 v6 v7
  have clause574 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause245 v0 v1 v2 hp v4 v5
    · exact clause573 v0 v1 v2 hp v3 v4 v5 v6
  have clause575 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause574 v0 v1 v2 hp v3 v4 v5
    · exact clause571 v0 v1 hp v3 v4
  have clause576 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause566 v0 v1 hp v2
    · exact clause575 v0 v1 hp v2 v3 v4
  have clause577 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause576 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause578 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause127 v2 hp v3 v4 v6 v7
    · exact clause95 v0 v1 v2 hp v5 v6
  have clause579 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause578 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause47 v0 v1 v3 hp v4 v6
  have clause580 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause579 v0 v1 v2 v3 v4 hp v5
    · exact clause577 v0 v1 v4 hp
  have clause581 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause566 v0 v1 hp v3
    · exact clause580 v0 v1 hp v2 v3 v4
  have clause582 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause581 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause583 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause37 v0 v1 v4 hp v5 v7
    · exact clause125 v2 v3 v4 hp v6 v7
  have clause584 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause583 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause95 v0 v1 v2 hp v4 v5
  have clause585 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause584 v0 v1 v2 hp v3 v4 v5
    · exact clause582 v0 v1 hp v3
  have clause586 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause585 v0 v1 v2 v3 hp v4
    · exact clause577 v0 v1 v3 hp
  have clause587 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause566 v0 v1 hp v2
    · exact clause586 v0 v1 hp v2 v3
  have clause588 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause587 v0 v1 v2 hp
    · exact clause548 hp
  have clause589 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause97 hp v2 v3 v4 v6 v7
    · exact clause79 v0 v1 hp v2 v5 v6
  have clause590 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause589 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause31 v0 v1 hp v3 v4 v6
  have clause591 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause590 v0 hp v1 v2 v3 v4 v5
    · exact clause588 v0 hp v3
  have clause592 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause591 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause593 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause29 v0 v1 hp v4 v5 v7
    · exact clause107 v2 v3 hp v4 v6 v7
  have clause594 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause593 v0 v1 hp v2 v3 v4 v5 v6
    · exact clause79 v0 v1 hp v2 v4 v5
  have clause595 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause592 v0 v2 hp v3 v4
    · exact clause594 v0 v1 v2 hp v3 v4 v5
  have clause596 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause595 v0 hp v1 v2 v3 v4
    · exact clause588 v0 hp v2
  have clause597 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause596 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause598 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause120 v0 v1 v2 v3 v4 v5 hp
    · exact clause121 v0 v1 v2 v3 v4 v5 hp
  have clause599 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause208 v0 v1 hp v2 v5 v6
    · exact clause598 hp v2 v3 v4 v6 v7
  have clause600 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause599 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause29 v0 v1 v3 hp v4 v6
  have clause601 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause597 v0 v2 v4 hp
    · exact clause600 v0 v1 v2 v3 v4 hp v5
  have clause602 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause601 v0 hp v1 v2 v3 v4
    · exact clause588 v0 hp v3
  have clause603 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause602 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause604 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause128 v0 v1 v2 v3 v4 v5 hp
    · exact clause129 v0 v1 v2 v3 v4 v5 hp
  have clause605 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause31 v0 v1 v4 hp v5 v7
    · exact clause604 v2 v3 v4 hp v6 v7
  have clause606 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause208 v0 v1 hp v2 v4 v5
    · exact clause605 v0 v1 hp v2 v3 v4 v5 v6
  have clause607 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause603 v0 v2 hp v3
    · exact clause606 v0 v1 v2 hp v3 v4 v5
  have clause608 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause597 v0 v2 v3 hp
    · exact clause607 v0 v1 v2 v3 hp v4
  have clause609 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause608 v0 hp v1 v2 v3
    · exact clause588 v0 hp v2
  have clause610 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause609 v0 v1 v2 hp
    · exact clause548 hp
  have clause611 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause116 v0 v1 v2 v3 v4 v5 hp
    · exact clause117 v0 v1 v2 v3 v4 v5 hp
  have clause612 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause611 hp v2 v3 v4 v6 v7
    · exact clause219 v0 v1 hp v2 v5 v6
  have clause613 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause29 v0 v1 hp v3 v4 v6
    · exact clause612 v0 v1 v2 hp v3 v4 v5 v6
  have clause614 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause610 v0 hp v3
    · exact clause613 v0 v1 hp v2 v3 v4 v5
  have clause615 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause614 v0 hp v1 v2 v3 v4
    · exact clause571 v0 hp v1 v2 v3
  have clause616 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause615 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause617 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause108 v0 v1 v2 v3 v4 v5 hp
    · exact clause109 v0 v1 v2 v3 v4 v5 hp
  have clause618 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause617 v2 v3 hp v4 v6 v7
    · exact clause31 v0 v1 hp v4 v5 v7
  have clause619 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause618 v0 v1 hp v2 v3 v4 v5 v6
    · exact clause219 v0 v1 hp v2 v4 v5
  have clause620 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause619 v0 v1 v2 hp v3 v4 v5
    · exact clause616 v0 hp v3 v4
  have clause621 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause610 v0 hp v2
    · exact clause620 v0 v1 hp v2 v3 v4
  have clause622 (v0 : P.lt 0 7 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause621 v0 hp v1 v2 v3
    · exact clause577 v0 hp v1 v2
  have clause623 (v0 : P.lt 0 7 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause622 v0 v1 v2 hp
    · exact clause548 hp
  have clause624 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause77 v0 v1 hp v2 v5 v6
    · exact clause133 hp v2 v3 v4 v6 v7
  have clause625 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause624 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause29 v0 v1 v3 hp v4 v6
  have clause626 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause625 v0 v1 v2 v3 v4 hp v5
    · exact clause623 v0 v4 hp
  have clause627 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause603 v0 hp v2 v3
    · exact clause626 v0 v1 hp v2 v3 v4
  have clause628 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause627 v0 hp v1 v2 v3
    · exact clause588 v0 hp v2
  have clause629 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause628 v0 v1 v2 hp
    · exact clause548 hp
  have clause630 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause31 v0 v1 v4 hp v5 v7
    · exact clause143 v2 v3 v4 hp v6 v7
  have clause631 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause77 v0 v1 hp v2 v4 v5
    · exact clause630 v0 v1 hp v2 v3 v4 v5 v6
  have clause632 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause629 v0 hp v3
    · exact clause631 v0 v1 v2 hp v3 v4 v5
  have clause633 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause632 v0 v1 v2 v3 hp v4
    · exact clause623 v0 v3 hp
  have clause634 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause610 v0 hp v2
    · exact clause633 v0 v1 hp v2 v3
  have clause635 (v0 : P.lt 0 7 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause634 v0 hp v1 v2
    · exact clause588 v0 hp v1
  have clause636 (v0 : P.lt 0 7 9 = true) (v1 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause635 v0 v1 hp
    · exact clause548 hp
  have clause637 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause59 v0 hp v1 v2 v5 v6
    · exact clause17 v0 hp v3 v4 v5 v7
  have clause638 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause637 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause143 v1 v2 hp v3 v5 v6
  have clause639 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause638 hp v0 v1 v2 v3 v4 v5
    · exact clause636 hp v3
  have clause640 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause639 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause641 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause133 v2 v3 hp v4 v6 v7
    · exact clause19 v0 v1 hp v4 v5 v7
  have clause642 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause59 v0 hp v1 v2 v4 v5
    · exact clause641 v0 hp v1 v2 v3 v4 v5 v6
  have clause643 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause642 v0 v1 v2 hp v3 v4 v5
    · exact clause640 v1 v2 hp v3 v4
  have clause644 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause643 hp v0 v1 v2 v3 v4
    · exact clause636 hp v2
  have clause645 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause644 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause646 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause138 v0 v1 v2 v3 v4 v5 hp
    · exact clause139 v0 v1 v2 v3 v4 v5 hp
  have clause647 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause646 v2 v3 v4 hp v6 v7
    · exact clause11 v0 v1 v4 hp v5 v7
  have clause648 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause647 v0 hp v1 v2 v3 v4 v5 v6
    · exact clause232 v0 hp v1 v2 v4 v5
  have clause649 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause645 v1 v2 v4 hp
    · exact clause648 v0 v1 v2 v3 v4 hp v5
  have clause650 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause649 hp v0 v1 v2 v3 v4
    · exact clause636 hp v3
  have clause651 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause650 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause652 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause134 v0 v1 v2 v3 v4 v5 hp
    · exact clause135 v0 v1 v2 v3 v4 v5 hp
  have clause653 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause1 v0 v1 v4 hp v5 v7
    · exact clause652 v2 v3 v4 hp v6 v7
  have clause654 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause653 v0 hp v1 v2 v3 v4 v5 v6
    · exact clause232 v0 hp v1 v2 v4 v5
  have clause655 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause654 v0 v1 v2 hp v3 v4 v5
    · exact clause651 v1 v2 hp v3
  have clause656 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause645 v1 v2 v3 hp
    · exact clause655 v0 v1 v2 v3 hp v4
  have clause657 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause656 hp v0 v1 v2 v3
    · exact clause636 hp v2
  have clause658 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause657 v0 v1 v2 hp
    · exact clause548 hp
  have clause659 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.lt 2 8 9 = true) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause125 v2 v3 v4 v5 hp v7
    · exact clause225 v0 v1 v2 v3 v6 hp
  have clause660 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause659 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause11 v0 v1 hp v4 v5 v6
  have clause661 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause660 v0 v1 v2 hp v3 v4 v5
    · exact clause658 v2 hp v4
  have clause662 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause661 hp v0 v1 v2 v3 v4
    · exact clause636 hp v3
  have clause663 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause662 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause664 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause1 v0 v1 hp v4 v5 v7
    · exact clause127 v2 v3 hp v4 v6 v7
  have clause665 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause664 v0 v1 v2 v3 v4 v5 hp v6
    · exact clause225 v0 v1 v2 v3 v5 hp
  have clause666 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause665 v0 v1 v2 v3 hp v4 v5
    · exact clause663 v1 v2 hp v4
  have clause667 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause666 v0 v1 v2 hp v3 v4
    · exact clause658 v2 hp v3
  have clause668 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause667 hp v0 v1 v2 v3
    · exact clause636 hp v2
  have clause669 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause668 v0 v1 v2 hp
    · exact clause548 hp
  have clause670 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause120 v0 v1 v2 v3 v4 v5 hp
    · exact clause121 v0 v1 v2 v3 v4 v5 hp
  have clause671 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.lt 2 8 9 = false) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause67 v0 v1 v2 v3 v6 hp
    · exact clause670 v2 v3 v4 v5 hp v7
  have clause672 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause671 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause17 v0 v1 v4 hp v5 v6
  have clause673 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause669 hp v1 v4
    · exact clause672 v0 hp v1 v2 v3 v4 v5
  have clause674 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause673 v0 v1 hp v2 v3 v4
    · exact clause658 v1 hp v3
  have clause675 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause674 hp v0 v1 v2 v3
    · exact clause636 hp v2
  have clause676 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause675 v0 v1 v2 hp
    · exact clause548 hp
  have clause677 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause128 v0 v1 v2 v3 v4 v5 hp
    · exact clause129 v0 v1 v2 v3 v4 v5 hp
  have clause678 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause19 v0 v1 v4 hp v5 v7
    · exact clause677 v2 v3 v4 hp v6 v7
  have clause679 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause67 v0 v1 v2 v3 v5 hp
    · exact clause678 v0 v1 v2 v3 v4 v5 hp v6
  have clause680 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause676 v2 hp v4
    · exact clause679 v0 v1 v2 v3 hp v4 v5
  have clause681 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause669 hp v1 v3
    · exact clause680 v0 hp v1 v2 v3 v4
  have clause682 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause681 v0 v1 hp v2 v3
    · exact clause658 v1 hp v2
  have clause683 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause682 hp v0 v1 v2
    · exact clause636 hp v1
  have clause684 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause683 v0 v1 hp
    · exact clause548 hp
  have clause685 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.lt 2 8 9 = true) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause107 v2 v3 v4 v5 hp v7
    · exact clause252 v0 v1 v2 v3 v6 hp
  have clause686 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause17 v0 v1 hp v4 v5 v6
    · exact clause685 v0 v1 v2 v3 hp v4 v5 v6
  have clause687 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause686 v0 v1 hp v2 v3 v4 v5
    · exact clause684 hp v4
  have clause688 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause687 hp v0 v1 v2 v3 v4
    · exact clause636 hp v3
  have clause689 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause688 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause690 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause97 v2 v3 hp v4 v6 v7
    · exact clause19 v0 v1 hp v4 v5 v7
  have clause691 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause690 v0 v1 v2 v3 v4 v5 hp v6
    · exact clause252 v0 v1 v2 v3 v5 hp
  have clause692 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause691 v0 v1 v2 v3 hp v4 v5
    · exact clause689 v1 v3 hp v4
  have clause693 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause692 v0 v1 hp v2 v3 v4
    · exact clause684 hp v3
  have clause694 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause693 hp v0 v1 v2 v3
    · exact clause636 hp v2
  have clause695 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause694 v0 v1 v2 hp
    · exact clause548 hp
  have clause696 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause108 v0 v1 v2 v3 v4 v5 hp
    · exact clause109 v0 v1 v2 v3 v4 v5 hp
  have clause697 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.lt 2 8 9 = false) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause65 v0 v1 v2 v3 v6 hp
    · exact clause696 v2 v3 v4 v5 hp v7
  have clause698 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause697 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause17 v0 v1 v4 hp v5 v6
  have clause699 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause695 v1 hp v4
    · exact clause698 v0 v1 v2 hp v3 v4 v5
  have clause700 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause699 v0 v1 hp v2 v3 v4
    · exact clause684 hp v3
  have clause701 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause700 hp v0 v1 v2 v3
    · exact clause636 hp v2
  have clause702 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 7 9 = false) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause701 v0 v1 v2 hp
    · exact clause548 hp
  have clause703 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause116 v0 v1 v2 v3 v4 v5 hp
    · exact clause117 v0 v1 v2 v3 v4 v5 hp
  have clause704 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause19 v0 v1 v4 hp v5 v7
    · exact clause703 v2 v3 v4 hp v6 v7
  have clause705 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause65 v0 v1 v2 v3 v5 hp
    · exact clause704 v0 v1 v2 v3 v4 v5 hp v6
  have clause706 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause702 v1 hp v4
    · exact clause705 v0 v1 v2 v3 hp v4 v5
  have clause707 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause695 v1 hp v3
    · exact clause706 v0 v1 v2 hp v3 v4
  have clause708 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause707 v0 v1 hp v2 v3
    · exact clause684 hp v2
  have clause709 (v0 : P.lt 0 8 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause708 hp v0 v1 v2
    · exact clause636 hp v1
  have clause710 (v0 : P.lt 0 8 9 = true) (v1 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause709 v0 v1 hp
    · exact clause548 hp
  have clause711 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.lt 2 8 9 = true) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause113 v2 v3 v4 v5 hp v7
    · exact clause213 v0 v1 v2 v3 v6 hp
  have clause712 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause711 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause11 v0 v1 hp v4 v5 v6
  have clause713 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause712 v0 hp v1 v2 v3 v4 v5
    · exact clause710 hp v4
  have clause714 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause713 v0 hp v1 v2 v3 v4
    · exact clause684 hp v3
  have clause715 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause714 hp v0 v1 v2 v3
    · exact clause636 hp v2
  have clause716 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause715 v0 v1 v2 hp
    · exact clause548 hp
  have clause717 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause1 v0 v1 hp v4 v5 v7
    · exact clause115 v2 v3 hp v4 v6 v7
  have clause718 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause717 v0 v1 v2 v3 v4 v5 hp v6
    · exact clause213 v0 v1 v2 v3 v5 hp
  have clause719 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause718 v0 v1 v2 v3 hp v4 v5
    · exact clause716 v3 hp v4
  have clause720 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause719 v0 hp v1 v2 v3 v4
    · exact clause710 hp v3
  have clause721 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause720 v0 hp v1 v2 v3
    · exact clause684 hp v2
  have clause722 (v0 : P.lt 1 8 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause721 hp v0 v1 v2
    · exact clause636 hp v1
  have clause723 (v0 : P.lt 1 8 9 = true) (v1 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause722 v0 v1 hp
    · exact clause548 hp
  have clause724 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause102 v0 v1 v2 v3 v4 v5 hp
    · exact clause103 v0 v1 v2 v3 v4 v5 hp
  have clause725 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.lt 2 8 9 = false) (v6 : P.sgn 0 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause49 v0 v1 v2 v3 v6 hp
    · exact clause724 v2 v3 v4 v5 hp v7
  have clause726 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause725 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause11 v0 v1 v4 hp v5 v6
  have clause727 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause726 v0 v1 v2 hp v3 v4 v5
    · exact clause723 hp v4
  have clause728 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause727 v0 hp v1 v2 v3 v4
    · exact clause710 hp v3
  have clause729 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 2 7 9 = true) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause728 v0 hp v1 v2 v3
    · exact clause684 hp v2
  have clause730 (v0 : P.lt 2 7 9 = true) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause729 hp v0 v1 v2
    · exact clause636 hp v1
  have clause731 (v0 : P.lt 2 7 9 = true) (v1 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause730 v0 v1 hp
    · exact clause548 hp
  have clause732 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause98 v0 v1 v2 v3 v4 v5 hp
    · exact clause99 v0 v1 v2 v3 v4 v5 hp
  have clause733 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause1 v0 v1 v4 hp v5 v7
    · exact clause732 v2 v3 v4 hp v6 v7
  have clause734 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause49 v0 v1 v2 v3 v5 hp
    · exact clause733 v0 v1 v2 v3 v4 v5 hp v6
  have clause735 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.sgn 0 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause734 v0 v1 v2 v3 hp v4 v5
    · exact clause731 hp v4
  have clause736 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.sgn 0 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause735 v0 v1 v2 hp v3 v4
    · exact clause723 hp v3
  have clause737 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause736 v0 hp v1 v2 v3
    · exact clause710 hp v2
  have clause738 (v0 : P.lt 0 7 9 = false) (v1 : P.sgn 0 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause737 v0 hp v1 v2
    · exact clause684 hp v1
  have clause739 (v0 : P.sgn 0 9 = 1) (v1 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause738 hp v0 v1
    · exact clause636 hp v0
  have clause740 (v0 : P.sgn 0 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause739 v0 hp
    · exact clause548 hp
  have clause741 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause98 v0 v1 v2 v3 v4 v5 hp
    · exact clause99 v0 v1 v2 v3 v4 v5 hp
  have clause742 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause741 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause743 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause24 v0 v1 v2 v3 v4 v5 hp
    · exact clause25 v0 v1 v2 v3 v4 v5 hp
  have clause744 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause48 hp v0 v1 v2 v5 v6
    · exact clause743 hp v0 v3 v4 v5 v7
  have clause745 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause744 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause742 v1 v2 v3 hp v5
  have clause746 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause745 v0 v1 v2 v3 hp v4 v5
  have clause747 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause746 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause748 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause102 v0 v1 v2 v3 v4 v5 hp
    · exact clause103 v0 v1 v2 v3 v4 v5 hp
  have clause749 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause748 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause750 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause32 v0 v1 v2 v3 v4 v5 hp
    · exact clause33 v0 v1 v2 v3 v4 v5 hp
  have clause751 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause749 v2 v3 v4 hp v6
    · exact clause750 v0 v1 v4 hp v5 v7
  have clause752 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause48 hp v0 v1 v2 v4 v5
    · exact clause751 hp v0 v1 v2 v3 v4 v5 v6
  have clause753 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause747 v0 v1 v2 hp v4
    · exact clause752 v0 v1 v2 hp v3 v4 v5
  have clause754 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause753 v0 v1 v2 hp v3 v4
  have clause755 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause754 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause756 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause2 v0 v1 v2 v3 v4 v5 hp
    · exact clause3 v0 v1 v2 v3 v4 v5 hp
  have clause757 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause756 hp v0 v3 v4 v5 v7
    · exact clause362 hp v0 v1 v2 v5 v6
  have clause758 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause757 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause107 v1 v2 hp v3 v5 v6
  have clause759 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause758 v0 v1 v2 v3 v4 hp v5
    · exact clause755 v0 v1 v2 hp
  have clause760 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause759 v0 v1 v2 v3 hp v4
  have clause761 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause760 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause762 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause6 v0 v1 v2 v3 v4 v5 hp
    · exact clause7 v0 v1 v2 v3 v4 v5 hp
  have clause763 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause97 v2 v3 hp v4 v6 v7
    · exact clause762 v0 v1 hp v4 v5 v7
  have clause764 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause763 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause362 hp v0 v1 v2 v4 v5
  have clause765 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause764 v0 v1 v2 hp v3 v4 v5
    · exact clause761 v0 v1 v2 hp
  have clause766 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause765 v0 v1 v2 v3 hp v4
    · exact clause755 v0 v1 v2 hp
  have clause767 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause766 v0 v1 v2 hp v3
  have clause768 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause767 v0 v1 v2 hp
    · exact clause548 hp
  have clause769 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause24 v0 v1 v2 v3 v4 v5 hp
    · exact clause25 v0 v1 v2 v3 v4 v5 hp
  have clause770 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause400 hp v0 v1 v2 v5 v6
    · exact clause769 hp v0 v3 v4 v5 v7
  have clause771 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause770 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause115 v1 v2 hp v3 v5 v6
  have clause772 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause768 v0 v1 hp
    · exact clause771 v0 v1 hp v2 v3 v4 v5
  have clause773 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause772 v0 v1 v2 hp v3 v4
  have clause774 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause773 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause775 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause32 v0 v1 v2 v3 v4 v5 hp
    · exact clause33 v0 v1 v2 v3 v4 v5 hp
  have clause776 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause113 v2 v3 hp v4 v6 v7
    · exact clause775 v0 v1 hp v4 v5 v7
  have clause777 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause400 hp v0 v1 v2 v4 v5
    · exact clause776 hp v0 v1 v2 v3 v4 v5 v6
  have clause778 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause774 v0 v1 hp v4
    · exact clause777 v0 v1 v2 hp v3 v4 v5
  have clause779 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause768 v0 v1 hp
    · exact clause778 v0 v1 hp v2 v3 v4
  have clause780 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause779 v0 v1 hp v2 v3
  have clause781 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause780 v0 v1 v2 hp
    · exact clause548 hp
  have clause782 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause116 v0 v1 v2 v3 v4 v5 hp
    · exact clause117 v0 v1 v2 v3 v4 v5 hp
  have clause783 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause782 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause784 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause2 v0 v1 v2 v3 v4 v5 hp
    · exact clause3 v0 v1 v2 v3 v4 v5 hp
  have clause785 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause784 v0 v1 hp v4 v5 v7
    · exact clause783 v2 v3 hp v4 v6
  have clause786 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause785 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause76 hp v0 v1 v2 v4 v5
  have clause787 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause781 v0 v1 hp
    · exact clause786 v0 v1 v2 v3 v4 hp v5
  have clause788 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause761 v0 v1 hp v2
    · exact clause787 v0 v1 hp v2 v3 v4
  have clause789 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause788 v0 v1 v2 hp v3
  have clause790 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = true) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause789 v0 v1 v2 hp
    · exact clause548 hp
  have clause791 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause108 v0 v1 v2 v3 v4 v5 hp
    · exact clause109 v0 v1 v2 v3 v4 v5 hp
  have clause792 (v0 : P.lt 1 7 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause791 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause793 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause6 v0 v1 v2 v3 v4 v5 hp
    · exact clause7 v0 v1 v2 v3 v4 v5 hp
  have clause794 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause792 v2 v3 hp v4 v6
    · exact clause793 v0 v1 hp v4 v5 v7
  have clause795 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause794 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause76 hp v0 v1 v2 v4 v5
  have clause796 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause795 v0 v1 v2 hp v3 v4 v5
    · exact clause790 v0 v1 hp
  have clause797 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause781 v0 v1 hp
    · exact clause796 v0 v1 v2 v3 hp v4
  have clause798 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause768 v0 v1 hp
    · exact clause797 v0 v1 hp v2 v3
  have clause799 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause798 v0 v1 hp v2
  have clause800 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause799 v0 v1 hp
    · exact clause548 hp
  have clause801 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause138 v0 v1 v2 v3 v4 v5 hp
    · exact clause139 v0 v1 v2 v3 v4 v5 hp
  have clause802 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause801 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause803 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause32 v0 v1 v2 v3 v4 v5 hp
    · exact clause33 v0 v1 v2 v3 v4 v5 hp
  have clause804 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause802 v2 v3 v4 hp v6
    · exact clause803 v0 v1 v4 hp v5 v7
  have clause805 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause58 hp v0 v1 v2 v4 v5
    · exact clause804 hp v0 v1 v2 v3 v4 v5 v6
  have clause806 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause800 v0 hp
    · exact clause805 v0 hp v1 v2 v3 v4 v5
  have clause807 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause806 v0 v1 v2 hp v3 v4
  have clause808 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause807 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause809 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause134 v0 v1 v2 v3 v4 v5 hp
    · exact clause135 v0 v1 v2 v3 v4 v5 hp
  have clause810 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause809 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause811 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause24 v0 v1 v2 v3 v4 v5 hp
    · exact clause25 v0 v1 v2 v3 v4 v5 hp
  have clause812 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 7 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause811 v0 v1 v4 hp v5 v7
    · exact clause810 v2 v3 v4 hp v6
  have clause813 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause58 hp v0 v1 v2 v4 v5
    · exact clause812 hp v0 v1 v2 v3 v4 v5 v6
  have clause814 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause813 v0 v1 v2 hp v3 v4 v5
    · exact clause808 v0 v2 hp v4
  have clause815 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause800 v0 hp
    · exact clause814 v0 hp v1 v2 v3 v4
  have clause816 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause815 v0 v1 hp v2 v3
  have clause817 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause816 v0 v1 v2 hp
    · exact clause548 hp
  have clause818 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause6 v0 v1 v2 v3 v4 v5 hp
    · exact clause7 v0 v1 v2 v3 v4 v5 hp
  have clause819 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause818 hp v0 v3 v4 v5 v7
    · exact clause348 hp v0 v1 v2 v5 v6
  have clause820 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause133 v1 v2 hp v3 v5 v6
    · exact clause819 v0 v1 v2 hp v3 v4 v5 v6
  have clause821 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause820 v0 v1 v2 v3 v4 hp v5
    · exact clause817 v0 v2 hp
  have clause822 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause800 v0 hp
    · exact clause821 v0 hp v1 v2 v3 v4
  have clause823 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause822 v0 v1 v2 hp v3
  have clause824 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause823 v0 v1 v2 hp
    · exact clause548 hp
  have clause825 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause2 v0 v1 v2 v3 v4 v5 hp
    · exact clause3 v0 v1 v2 v3 v4 v5 hp
  have clause826 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause825 v0 v1 hp v4 v5 v7
    · exact clause143 v2 v3 hp v4 v6 v7
  have clause827 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause826 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause348 hp v0 v1 v2 v4 v5
  have clause828 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause824 v0 v2 hp
    · exact clause827 v0 v1 v2 hp v3 v4 v5
  have clause829 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause828 v0 v1 v2 v3 hp v4
    · exact clause817 v0 v2 hp
  have clause830 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause800 v0 hp
    · exact clause829 v0 hp v1 v2 v3
  have clause831 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause830 v0 v1 hp v2
  have clause832 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 8 9 = true) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause831 v0 v1 hp
    · exact clause548 hp
  have clause833 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause32 v0 v1 v2 v3 v4 v5 hp
    · exact clause33 v0 v1 v2 v3 v4 v5 hp
  have clause834 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause321 hp v0 v1 v2 v5 v6
    · exact clause833 hp v0 v3 v4 v5 v7
  have clause835 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause125 v1 v2 hp v3 v5 v6
    · exact clause834 v0 v1 v2 hp v3 v4 v5 v6
  have clause836 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause835 v0 v1 hp v2 v3 v4 v5
    · exact clause832 v0 hp
  have clause837 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause800 v0 hp
    · exact clause836 v0 hp v1 v2 v3 v4
  have clause838 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause837 v0 v1 hp v2 v3
  have clause839 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause838 v0 v1 v2 hp
    · exact clause548 hp
  have clause840 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause24 v0 v1 v2 v3 v4 v5 hp
    · exact clause25 v0 v1 v2 v3 v4 v5 hp
  have clause841 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause840 v0 v1 hp v4 v5 v7
    · exact clause127 v2 v3 hp v4 v6 v7
  have clause842 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause321 hp v0 v1 v2 v4 v5
    · exact clause841 hp v0 v1 v2 v3 v4 v5 v6
  have clause843 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause842 v0 v1 v2 hp v3 v4 v5
    · exact clause839 v0 hp v4
  have clause844 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause843 v0 v1 hp v2 v3 v4
    · exact clause832 v0 hp
  have clause845 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause800 v0 hp
    · exact clause844 v0 hp v1 v2 v3
  have clause846 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 1 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause845 v0 hp v1 v2
  have clause847 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause846 v0 v1 hp
    · exact clause548 hp
  have clause848 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause120 v0 v1 v2 v3 v4 v5 hp
    · exact clause121 v0 v1 v2 v3 v4 v5 hp
  have clause849 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause848 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause850 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause6 v0 v1 v2 v3 v4 v5 hp
    · exact clause7 v0 v1 v2 v3 v4 v5 hp
  have clause851 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause849 v2 v3 hp v4 v6
    · exact clause850 v0 v1 hp v4 v5 v7
  have clause852 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause851 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause78 hp v0 v1 v2 v4 v5
  have clause853 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause847 v0 hp
    · exact clause852 v0 v1 v2 v3 v4 hp v5
  have clause854 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause853 v0 v1 hp v2 v3 v4
    · exact clause832 v0 hp
  have clause855 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause800 v0 hp
    · exact clause854 v0 hp v1 v2 v3
  have clause856 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause855 v0 v1 hp v2
  have clause857 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 2 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause856 v0 v1 hp
    · exact clause548 hp
  have clause858 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 1 2
    · exact clause128 v0 v1 v2 v3 v4 v5 hp
    · exact clause129 v0 v1 v2 v3 v4 v5 hp
  have clause859 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause858 v0 v1 v2 v3 v4 hp
    · exact clause548 hp
  have clause860 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause2 v0 v1 v2 v3 v4 v5 hp
    · exact clause3 v0 v1 v2 v3 v4 v5 hp
  have clause861 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = false) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause860 v0 v1 hp v4 v5 v7
    · exact clause859 v2 v3 hp v4 v6
  have clause862 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause861 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause78 hp v0 v1 v2 v4 v5
  have clause863 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause857 v0 hp
    · exact clause862 v0 v1 v2 hp v3 v4 v5
  have clause864 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause847 v0 hp
    · exact clause863 v0 v1 v2 v3 hp v4
  have clause865 (v0 : P.lt 0 8 9 = false) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause864 v0 v1 hp v2 v3
    · exact clause832 v0 hp
  have clause866 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause800 v0 hp
    · exact clause865 v0 hp v1 v2
  have clause867 (v0 : P.lt 0 8 9 = false) (v1 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause866 v0 hp v1
  have clause868 (v0 : P.lt 0 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause867 v0 hp
    · exact clause548 hp
  have clause869 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause38 v0 v1 v2 v3 v4 v5 hp
    · exact clause39 v0 v1 v2 v3 v4 v5 hp
  have clause870 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause66 hp v0 v1 v2 v5 v6
    · exact clause869 hp v0 v3 v4 v5 v7
  have clause871 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause849 v1 v2 v3 hp v5
    · exact clause870 v0 v1 v2 v3 hp v4 v5 v6
  have clause872 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause871 hp v0 v1 v2 v3 v4 v5
  have clause873 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause872 v0 v1 v2 hp v3 v4
  have clause874 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 7 9 = false) (v3 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause873 v0 v1 v2 v3 hp
    · exact clause548 hp
  have clause875 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause42 v0 v1 v2 v3 v4 v5 hp
    · exact clause43 v0 v1 v2 v3 v4 v5 hp
  have clause876 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 7 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause875 v0 v1 v4 hp v5 v7
    · exact clause859 v2 v3 v4 hp v6
  have clause877 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause66 hp v0 v1 v2 v4 v5
    · exact clause876 hp v0 v1 v2 v3 v4 v5 v6
  have clause878 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause874 v1 v2 hp v4
    · exact clause877 v0 v1 v2 hp v3 v4 v5
  have clause879 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause878 hp v0 v1 v2 v3 v4
  have clause880 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause879 v0 v1 hp v2 v3
  have clause881 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause880 v0 v1 v2 hp
    · exact clause548 hp
  have clause882 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause12 v0 v1 v2 v3 v4 v5 hp
    · exact clause13 v0 v1 v2 v3 v4 v5 hp
  have clause883 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause882 hp v0 v3 v4 v5 v7
    · exact clause523 hp v0 v1 v2 v5 v6
  have clause884 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause883 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause127 v1 v2 hp v3 v5 v6
  have clause885 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause884 v0 v1 v2 v3 v4 hp v5
    · exact clause881 v1 v2 hp
  have clause886 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause885 hp v0 v1 v2 v3 v4
  have clause887 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause886 v0 v1 v2 hp v3
  have clause888 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.lt 2 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause887 v0 v1 v2 hp
    · exact clause548 hp
  have clause889 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause20 v0 v1 v2 v3 v4 v5 hp
    · exact clause21 v0 v1 v2 v3 v4 v5 hp
  have clause890 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause125 v2 v3 hp v4 v6 v7
    · exact clause889 v0 v1 hp v4 v5 v7
  have clause891 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause890 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause523 hp v0 v1 v2 v4 v5
  have clause892 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause888 v1 v2 hp
    · exact clause891 v0 v1 v2 hp v3 v4 v5
  have clause893 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause892 v0 v1 v2 v3 hp v4
    · exact clause881 v1 v2 hp
  have clause894 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause893 hp v0 v1 v2 v3
  have clause895 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause894 v0 v1 hp v2
  have clause896 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 1 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause895 v0 v1 hp
    · exact clause548 hp
  have clause897 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause38 v0 v1 v2 v3 v4 v5 hp
    · exact clause39 v0 v1 v2 v3 v4 v5 hp
  have clause898 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause428 hp v0 v1 v2 v5 v6
    · exact clause897 hp v0 v3 v4 v5 v7
  have clause899 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause898 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause143 v1 v2 hp v3 v5 v6
  have clause900 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause896 v1 hp
    · exact clause899 v0 v1 hp v2 v3 v4 v5
  have clause901 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause900 hp v0 v1 v2 v3 v4
  have clause902 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause901 v0 v1 hp v2 v3
  have clause903 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause902 v0 v1 v2 hp
    · exact clause548 hp
  have clause904 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause20 v0 v1 v2 v3 v4 v5 hp
    · exact clause21 v0 v1 v2 v3 v4 v5 hp
  have clause905 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause810 v2 v3 hp v4 v6
    · exact clause904 v0 v1 hp v4 v5 v7
  have clause906 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause905 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause94 hp v0 v1 v2 v4 v5
  have clause907 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause903 v1 v3 hp
    · exact clause906 v0 v1 v2 v3 v4 hp v5
  have clause908 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause896 v1 hp
    · exact clause907 v0 v1 hp v2 v3 v4
  have clause909 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause908 hp v0 v1 v2 v3
  have clause910 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause909 v0 v1 hp v2
  have clause911 (v0 : P.lt 1 7 9 = true) (v1 : P.lt 2 8 9 = true) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause910 v0 v1 hp
    · exact clause548 hp
  have clause912 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause12 v0 v1 v2 v3 v4 v5 hp
    · exact clause13 v0 v1 v2 v3 v4 v5 hp
  have clause913 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = true) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause912 v0 v1 hp v4 v5 v7
    · exact clause802 v2 v3 hp v4 v6
  have clause914 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause913 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause94 hp v0 v1 v2 v4 v5
  have clause915 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause914 v0 v1 v2 hp v3 v4 v5
    · exact clause911 v1 hp
  have clause916 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause881 v1 hp v3
    · exact clause915 v0 v1 hp v2 v3 v4
  have clause917 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause916 hp v0 v1 v2 v3
  have clause918 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause917 v0 hp v1 v2
  have clause919 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause918 v0 v1 hp
    · exact clause548 hp
  have clause920 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause42 v0 v1 v2 v3 v4 v5 hp
    · exact clause43 v0 v1 v2 v3 v4 v5 hp
  have clause921 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause428 hp v0 v1 v2 v5 v6
    · exact clause920 hp v0 v3 v4 v5 v7
  have clause922 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause133 v1 v2 hp v3 v5 v6
    · exact clause921 v0 v1 v2 hp v3 v4 v5 v6
  have clause923 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause922 v0 v1 v2 v3 v4 hp v5
    · exact clause919 v1 hp
  have clause924 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.lt 1 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause923 v0 v1 v2 hp v3 v4
    · exact clause911 v1 hp
  have clause925 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = true) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause896 v1 hp
    · exact clause924 v0 v1 hp v2 v3
  have clause926 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause925 hp v0 v1 v2
  have clause927 (v0 : P.lt 1 7 9 = true) (v1 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause926 v0 hp v1
  have clause928 (v0 : P.lt 1 7 9 = true) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause927 v0 hp
    · exact clause548 hp
  have clause929 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause12 v0 v1 v2 v3 v4 v5 hp
    · exact clause13 v0 v1 v2 v3 v4 v5 hp
  have clause930 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause929 hp v0 v3 v4 v5 v7
    · exact clause478 hp v0 v1 v2 v5 v6
  have clause931 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause930 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause115 v1 v2 hp v3 v5 v6
  have clause932 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause931 v0 hp v1 v2 v3 v4 v5
    · exact clause928 hp
  have clause933 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause932 hp v0 v1 v2 v3 v4
  have clause934 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause933 v0 v1 hp v2 v3
  have clause935 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause934 v0 v1 v2 hp
    · exact clause548 hp
  have clause936 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause42 v0 v1 v2 v3 v4 v5 hp
    · exact clause43 v0 v1 v2 v3 v4 v5 hp
  have clause937 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause792 v2 v3 hp v4 v6
    · exact clause936 v0 v1 hp v4 v5 v7
  have clause938 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause64 hp v0 v1 v2 v4 v5
    · exact clause937 hp v0 v1 v2 v3 v4 v5 v6
  have clause939 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause935 v2 v3 hp
    · exact clause938 v0 v1 v2 v3 v4 hp v5
  have clause940 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = true) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause939 v0 hp v1 v2 v3 v4
    · exact clause928 hp
  have clause941 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause940 hp v0 v1 v2 v3
  have clause942 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause941 v0 v1 hp v2
  have clause943 (v0 : P.lt 1 8 9 = true) (v1 : P.lt 2 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause942 v0 v1 hp
    · exact clause548 hp
  have clause944 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause12 v0 v1 v2 v3 v4 v5 hp
    · exact clause13 v0 v1 v2 v3 v4 v5 hp
  have clause945 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause944 v0 v1 hp v4 v5 v7
    · exact clause749 v2 v3 hp v4 v6
  have clause946 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause945 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause84 hp v0 v1 v2 v4 v5
  have clause947 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause946 v0 v1 hp v2 v3 v4 v5
    · exact clause943 hp v2
  have clause948 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause947 v0 hp v1 v2 v3 v4
    · exact clause928 hp
  have clause949 (v0 : P.lt 2 8 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause948 hp v0 v1 v2 v3
  have clause950 (v0 : P.lt 2 8 9 = false) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause949 v0 hp v1 v2
  have clause951 (v0 : P.lt 2 8 9 = false) (v1 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause950 v0 v1 hp
    · exact clause548 hp
  have clause952 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause42 v0 v1 v2 v3 v4 v5 hp
    · exact clause43 v0 v1 v2 v3 v4 v5 hp
  have clause953 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = false) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause416 hp v0 v1 v2 v5 v6
    · exact clause952 hp v0 v3 v4 v5 v7
  have clause954 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause97 v1 v2 hp v3 v5 v6
    · exact clause953 v0 v1 v2 hp v3 v4 v5 v6
  have clause955 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = false) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause954 v0 v1 v2 v3 v4 hp v5
    · exact clause951 v3 hp
  have clause956 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause955 v0 v1 hp v2 v3 v4
    · exact clause943 hp v2
  have clause957 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 2 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause956 v0 hp v1 v2 v3
    · exact clause928 hp
  have clause958 (v0 : P.lt 2 8 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause957 hp v0 v1 v2
  have clause959 (v0 : P.lt 2 8 9 = false) (v1 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause958 v0 hp v1
  have clause960 (v0 : P.lt 2 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause959 v0 hp
    · exact clause548 hp
  have clause961 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause38 v0 v1 v2 v3 v4 v5 hp
    · exact clause39 v0 v1 v2 v3 v4 v5 hp
  have clause962 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause961 v0 v1 hp v4 v5 v7
    · exact clause107 v2 v3 hp v4 v6 v7
  have clause963 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause416 hp v0 v1 v2 v4 v5
    · exact clause962 hp v0 v1 v2 v3 v4 v5 v6
  have clause964 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = 1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause960 hp
    · exact clause963 v0 v1 v2 hp v3 v4 v5
  have clause965 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = 1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause964 v0 hp v1 v2 v3 v4
    · exact clause928 hp
  have clause966 (v0 : P.lt 1 8 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = 1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause965 hp v0 v1 v2 v3
  have clause967 (v0 : P.lt 1 8 9 = false) (v1 : P.sgn 1 9 = 1) (v2 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause966 v0 hp v1 v2
  have clause968 (v0 : P.lt 1 8 9 = false) (v1 : P.sgn 1 9 = 1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause967 v0 v1 hp
    · exact clause548 hp
  have clause969 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause20 v0 v1 v2 v3 v4 v5 hp
    · exact clause21 v0 v1 v2 v3 v4 v5 hp
  have clause970 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = false) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause742 v2 v3 hp v4 v6
    · exact clause969 v0 v1 hp v4 v5 v7
  have clause971 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause970 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause84 hp v0 v1 v2 v4 v5
  have clause972 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause968 v2 hp
    · exact clause971 v0 v1 v2 v3 v4 hp v5
  have clause973 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = false) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause960 hp
    · exact clause972 v0 v1 v2 hp v3 v4
  have clause974 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 8 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause973 v0 hp v1 v2 v3
    · exact clause928 hp
  have clause975 (v0 : P.lt 1 8 9 = false) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause974 hp v0 v1 v2
  have clause976 (v0 : P.lt 1 8 9 = false) (v1 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause975 v0 hp v1
  have clause977 (v0 : P.lt 1 8 9 = false) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause976 v0 hp
    · exact clause548 hp
  have clause978 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = false) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause38 v0 v1 v2 v3 v4 v5 hp
    · exact clause39 v0 v1 v2 v3 v4 v5 hp
  have clause979 (v0 : P.lt 0 7 9 = true) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 1 7 9 = false) (v3 : P.lt 1 8 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = -1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause978 v0 v1 hp v4 v5 v7
    · exact clause783 v2 v3 hp v4 v6
  have clause980 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause64 hp v0 v1 v2 v4 v5
    · exact clause979 hp v0 v1 v2 v3 v4 v5 v6
  have clause981 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 1 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause977 hp
    · exact clause980 v0 v1 hp v2 v3 v4 v5
  have clause982 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 1 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause960 hp
    · exact clause981 v0 v1 hp v2 v3 v4
  have clause983 (v0 : P.lt 0 8 9 = true) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 1 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause982 v0 hp v1 v2 v3
    · exact clause928 hp
  have clause984 (v0 : P.sgn 0 9 = -1) (v1 : P.sgn 1 9 = -1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause983 hp v0 v1 v2
  have clause985 (v0 : P.sgn 1 9 = -1) (v1 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause984 hp v0 v1
  have clause986 (v0 : P.sgn 1 9 = -1) : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause985 v0 hp
    · exact clause548 hp
  have clause987 (v0 : P.lt 0 7 9 = false) (v1 : P.lt 0 8 9 = true) (v2 : P.lt 2 7 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 9 0 2
    · exact clause20 v0 v1 v2 v3 v4 v5 hp
    · exact clause21 v0 v1 v2 v3 v4 v5 hp
  have clause988 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 7 9 = true) (v4 : P.lt 2 8 9 = true) (v5 : P.sgn 0 9 = -1) (v6 : P.sgn 1 9 = 1) (v7 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 7 9
    · exact clause987 hp v0 v3 v4 v5 v7
    · exact clause478 hp v0 v1 v2 v5 v6
  have clause989 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 1 9 = 1) (v6 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 7 9
    · exact clause113 v1 v2 hp v3 v5 v6
    · exact clause988 v0 v1 v2 hp v3 v4 v5 v6
  have clause990 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 1 8 9 = true) (v3 : P.lt 2 8 9 = true) (v4 : P.sgn 0 9 = -1) (v5 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 1 9 (by decide) with hp | hp
    · exact clause989 v0 v1 v2 v3 v4 hp v5
    · exact clause986 hp
  have clause991 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.lt 2 8 9 = true) (v3 : P.sgn 0 9 = -1) (v4 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 8 9
    · exact clause977 hp
    · exact clause990 v0 v1 hp v2 v3 v4
  have clause992 (v0 : P.lt 0 8 9 = true) (v1 : P.lt 1 7 9 = false) (v2 : P.sgn 0 9 = -1) (v3 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 2 8 9
    · exact clause960 hp
    · exact clause991 v0 v1 hp v2 v3
  have clause993 (v0 : P.lt 0 8 9 = true) (v1 : P.sgn 0 9 = -1) (v2 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 1 7 9
    · exact clause992 v0 hp v1 v2
    · exact clause928 hp
  have clause994 (v0 : P.sgn 0 9 = -1) (v1 : P.sgn 2 9 = 1) : False := by
    cases hp : P.lt 0 8 9
    · exact clause868 hp
    · exact clause993 hp v0 v1
  have clause995 (v0 : P.sgn 2 9 = 1) : False := by
    rcases P.sgn_val 0 9 (by decide) with hp | hp
    · exact clause740 hp
    · exact clause994 hp v0
  have clause996  : False := by
    rcases P.sgn_val 2 9 (by decide) with hp | hp
    · exact clause995 hp
    · exact clause548 hp
  exact clause996

theorem nine_vertex_entry_4 : (instances 9)[4]? =
    some ("dumbbell_3_3_4_rot0", nineVertex4) := rfl

end Thrackle

#print axioms Thrackle.nine_vertex_case_4
#print axioms Thrackle.nine_vertex_entry_4
