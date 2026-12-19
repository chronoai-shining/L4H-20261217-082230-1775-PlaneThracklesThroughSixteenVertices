import ThrackleFormula.Spec
namespace Thrackle
def sevenVertex1 : Inst := ⟨7, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 0)], [(0, [0, 3, 2, 7])]⟩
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
theorem seven_vertex_case_1 (P : Pattern sevenVertex1) : ¬ Satisfies P := by
  intro h
  have h92 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h95 := k2Parity P 0 4 5 4 5 5 6 <|
    h.k2 0 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h96 := k2Parity P 0 4 6 4 5 6 7 <|
    h.k2 0 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h97 := k2Parity P 0 5 6 5 6 6 7 <|
    h.k2 0 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h136 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h139 := k2Parity P 2 4 5 4 5 5 6 <|
    h.k2 2 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h140 := k2Parity P 2 4 6 4 5 6 7 <|
    h.k2 2 (by decide) 4 6 4 5 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h141 := k2Parity P 2 5 6 5 6 6 7 <|
    h.k2 2 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h151 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h153 := h.k1 4 (by decide) 0 0 3 7 0 (by decide) (by decide) (by decide)
  have h155 := h.k1 4 (by decide) 0 3 2 7 0 (by decide) (by decide) (by decide)
  have h160 := k2Parity P 4 0 1 0 3 0 1 <|
    h.k2 4 (by decide) 0 1 0 3 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h161 := k2Parity P 4 0 2 0 3 1 2 <|
    h.k2 4 (by decide) 0 2 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h169 := k2Parity P 4 0 2 2 3 1 2 <|
    h.k2 4 (by decide) 0 2 2 3 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h178 := k2Parity P 4 0 5 3 7 5 6 <|
    h.k2 4 (by decide) 0 5 3 7 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h179 := k2Parity P 4 0 6 3 7 6 7 <|
    h.k2 4 (by decide) 0 6 3 7 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h185 := k2Parity P 4 5 6 5 6 6 7 <|
    h.k2 4 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h187 := h.k1 5 (by decide) 0 0 3 7 0 (by decide) (by decide) (by decide)
  have h189 := h.k1 5 (by decide) 0 3 2 7 0 (by decide) (by decide) (by decide)
  have h197 := k2Parity P 5 0 6 0 3 6 7 <|
    h.k2 5 (by decide) 0 6 0 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h205 := k2Parity P 5 0 6 2 3 6 7 <|
    h.k2 5 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h212 := k2Parity P 5 0 3 3 7 3 4 <|
    h.k2 5 (by decide) 0 3 3 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h219 := k2Parity P 5 3 6 3 4 6 7 <|
    h.k2 5 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h221 := h.k1 6 (by decide) 0 0 3 7 0 (by decide) (by decide) (by decide)
  have h223 := h.k1 6 (by decide) 0 3 2 7 0 (by decide) (by decide) (by decide)
  have h232 := k2Parity P 6 0 1 0 7 0 1 <|
    h.k2 6 (by decide) 0 1 0 7 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h233 := k2Parity P 6 0 2 0 7 1 2 <|
    h.k2 6 (by decide) 0 2 0 7 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h241 := k2Parity P 6 0 2 2 7 1 2 <|
    h.k2 6 (by decide) 0 2 2 7 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h246 := k2Parity P 6 0 3 3 7 3 4 <|
    h.k2 6 (by decide) 0 3 3 7 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h247 := k2Parity P 6 0 4 3 7 4 5 <|
    h.k2 6 (by decide) 0 4 3 7 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h261 := k2Parity P 7 3 4 3 4 4 5 <|
    h.k2 7 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h262 := k2Parity P 7 3 5 3 4 5 6 <|
    h.k2 7 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h263 := k2Parity P 7 4 5 4 5 5 6 <|
    h.k2 7 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have clause0 (v0 : P.lt 0 4 5 = true) (v1 : P.lt 0 5 6 = true) (v2 : P.lt 0 4 6 = false) : False := by
    have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 0 4 5 6 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause1 (v0 : P.lt 0 4 5 = false) (v1 : P.lt 0 5 6 = false) (v2 : P.lt 0 4 6 = true) : False := by
    have rev0 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 0 6 5 4 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause2 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = true) (v2 : P.lt 2 4 6 = false) : False := by
    have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 2 4 5 6 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause3 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 6 = true) : False := by
    have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 2 6 5 4 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause4 (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) : False := by
    have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 4 0 1 2 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause5 (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
    have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause6 (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 4 0 7 = false) : False := by
    have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 4 0 6 7 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause7 (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 4 2 7 = false) : False := by
    have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 4 2 6 7 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause8 (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) : False := by
    have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 6 0 1 2 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause9 (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) : False := by
    have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 6 2 1 0 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause10 (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) : False := by
    have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 0 5 (by decide)
    have equation := h92
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause11 (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = false) (v4 : P.sgn 0 6 = 1) (v5 : P.lt 0 5 6 = true) : False := by
    have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 0 5 (by decide)
    have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 6 (by decide)
    have rev5 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
    have equation := h95
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation
  have clause12 (v0 : P.lt 4 0 6 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = 1) (v3 : P.lt 0 4 5 = true) (v4 : P.sgn 0 6 = 1) (v5 : P.lt 0 5 6 = false) : False := by
    have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 0 5 (by decide)
    have rev3 := P.not_lt 0 4 5 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 0 6 (by decide)
    have rev5 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
    have equation := h95
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation
  have clause13 (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.lt 0 4 6 = false) : False := by
    have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 0 4 (by decide)
    have rev4 := P.sgn_anti 0 5 (by decide)
    have rev5 := P.sgn_anti 0 6 (by decide)
    have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
    have equation := h96
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause14 (v0 : P.lt 4 0 6 = false) (v1 : P.lt 4 0 7 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.lt 0 4 6 = true) : False := by
    have rev0 := P.not_lt 4 0 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 0 4 (by decide)
    have rev4 := P.sgn_anti 0 5 (by decide)
    have rev5 := P.sgn_anti 0 6 (by decide)
    have rev6 := P.not_lt 0 4 6 (by decide) (by decide) (by decide)
    have equation := h96
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause15 (v0 : P.lt 5 0 7 = false) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 5 6 = true) : False := by
    have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 5 (by decide)
    have rev2 := P.sgn_anti 0 6 (by decide)
    have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
    have equation := h97
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause16 (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 5 6 = true) : False := by
    have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 5 (by decide)
    have rev2 := P.sgn_anti 0 6 (by decide)
    have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
    have equation := h97
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause17 (v0 : P.lt 5 0 7 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 0 6 = 1) (v3 : P.lt 0 5 6 = false) : False := by
    have rev0 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 5 (by decide)
    have rev2 := P.sgn_anti 0 6 (by decide)
    have rev3 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
    have equation := h97
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause18 (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) : False := by
    have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 2 5 (by decide)
    have equation := h136
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause19 (v0 : P.lt 4 2 6 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 2 4 5 = false) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 2 5 6 = true) : False := by
    have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 2 5 (by decide)
    have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 6 (by decide)
    have rev5 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have equation := h139
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation
  have clause20 (v0 : P.lt 4 2 6 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 2 4 5 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 2 5 6 = false) : False := by
    have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 2 5 (by decide)
    have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 6 (by decide)
    have rev5 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have equation := h139
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation
  have clause21 (v0 : P.lt 4 2 6 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 5 2 7 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 2 4 6 = true) : False := by
    have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 4 (by decide)
    have rev4 := P.sgn_anti 2 5 (by decide)
    have rev5 := P.sgn_anti 2 6 (by decide)
    have rev6 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have equation := h140
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause22 (v0 : P.lt 4 2 6 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 5 2 7 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 2 4 6 = false) : False := by
    have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 4 (by decide)
    have rev4 := P.sgn_anti 2 5 (by decide)
    have rev5 := P.sgn_anti 2 6 (by decide)
    have rev6 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have equation := h140
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause23 (v0 : P.lt 5 2 7 = false) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 2 6 = 1) (v3 : P.lt 2 5 6 = false) : False := by
    have rev0 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 5 (by decide)
    have rev2 := P.sgn_anti 2 6 (by decide)
    have rev3 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have equation := h141
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause24 (v0 : P.lt 5 2 7 = true) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 2 6 = 1) (v3 : P.lt 2 5 6 = false) : False := by
    have rev0 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 5 (by decide)
    have rev2 := P.sgn_anti 2 6 (by decide)
    have rev3 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have equation := h141
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause25 (v0 : P.lt 5 2 7 = true) (v1 : P.sgn 2 5 = 1) (v2 : P.sgn 2 6 = 1) (v3 : P.lt 2 5 6 = true) : False := by
    have rev0 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 5 (by decide)
    have rev2 := P.sgn_anti 2 6 (by decide)
    have rev3 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have equation := h141
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause26 (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = true) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 3 6 (by decide)
    have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have equation := h151
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause27 (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 4 7 = -1) : False := by
    have rev0 := P.sgn_anti 0 4 (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have equation := h153
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      rev0, v0, rev1, v1] at equation
  have clause28 (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 4 7 = 1) (v2 : P.lt 4 0 7 = true) : False := by
    have rev0 := P.sgn_anti 0 4 (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.not_lt 4 0 7 (by decide) (by decide) (by decide)
    have equation := h153
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause29 (v0 : P.sgn 4 7 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 2 7 = true) : False := by
    have rev0 := P.sgn_anti 4 7 (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have equation := h155
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause30 (v0 : P.sgn 4 7 = 1) (v1 : P.sgn 2 4 = 1) : False := by
    have rev0 := P.sgn_anti 4 7 (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have equation := h155
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      rev0, v0, rev1, v1] at equation
  have clause31 (v0 : P.lt 1 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.lt 4 0 1 = false) : False := by
    have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 1 4 (by decide)
    have rev3 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
    have equation := h160
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause32 (v0 : P.lt 1 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.lt 4 0 1 = true) : False := by
    have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 1 4 (by decide)
    have rev3 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
    have equation := h160
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause33 (v0 : P.lt 1 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 1 4 = 1) : False := by
    have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 1 4 (by decide)
    have equation := h160
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause34 (v0 : P.lt 1 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 4 = -1) (v4 : P.lt 4 0 2 = true) : False := by
    have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 1 4 (by decide)
    have rev3 := P.sgn_anti 2 4 (by decide)
    have rev4 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have equation := h161
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause35 (v0 : P.lt 1 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 4 = -1) (v4 : P.lt 4 0 2 = false) : False := by
    have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 1 4 (by decide)
    have rev3 := P.sgn_anti 2 4 (by decide)
    have rev4 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have equation := h161
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause36 (v0 : P.lt 1 3 4 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.lt 4 1 2 = false) : False := by
    have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 1 4 (by decide)
    have rev3 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have equation := h169
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause37 (v0 : P.lt 1 3 4 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 1 4 = 1) : False := by
    have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 1 4 (by decide)
    have equation := h169
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause38 (v0 : P.lt 1 3 4 = true) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.lt 4 1 2 = true) : False := by
    have rev0 := P.not_lt 1 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 1 4 (by decide)
    have rev3 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have equation := h169
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause39 (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause40 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have rev4 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause41 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause42 (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = 1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause43 (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = -1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause44 (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause45 (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 4 6 7 = true) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause46 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = 1) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause47 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = -1) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause48 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause49 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 4 6 7 = true) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause50 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.lt 4 6 7 = true) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause51 (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 5 7 = -1) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.lt 5 0 3 = true) : False := by
    have rev0 := P.sgn_anti 0 5 (by decide)
    have rev1 := P.sgn_anti 5 7 (by decide)
    have rev2 := P.not_lt 5 0 7 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 3 5 (by decide)
    have rev4 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
    have equation := h187
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause52 (v0 : P.sgn 3 5 = 1) (v1 : P.sgn 5 7 = 1) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 2 3 = true) (v5 : P.lt 5 2 7 = false) : False := by
    have rev0 := P.sgn_anti 3 5 (by decide)
    have rev1 := P.sgn_anti 5 7 (by decide)
    have rev2 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 5 (by decide)
    have rev4 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have rev5 := P.not_lt 5 2 7 (by decide) (by decide) (by decide)
    have equation := h189
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation
  have clause53 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.lt 5 0 3 = true) (v5 : P.sgn 5 7 = -1) : False := by
    have rev0 := P.not_lt 0 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 0 5 (by decide)
    have rev3 := P.sgn_anti 3 5 (by decide)
    have rev4 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
    have rev5 := P.sgn_anti 5 7 (by decide)
    have equation := h197
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation
  have clause54 (v0 : P.lt 2 5 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = 1) (v4 : P.lt 5 2 3 = true) (v5 : P.sgn 5 7 = 1) : False := by
    have rev0 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 2 5 (by decide)
    have rev3 := P.sgn_anti 3 5 (by decide)
    have rev4 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have rev5 := P.sgn_anti 5 7 (by decide)
    have equation := h205
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5] at equation
  have clause55 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 3 7 = true) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h212
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause56 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 3 7 = true) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h212
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause57 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 3 7 = false) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h212
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause58 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 5 3 7 = false) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h212
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause59 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 3 7 = false) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h212
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause60 (v0 : P.lt 3 5 6 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 5 7 = 1) : False := by
    have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 3 5 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have equation := h219
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause61 (v0 : P.lt 3 5 6 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 5 7 = 1) (v4 : P.lt 5 3 7 = false) : False := by
    have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 3 5 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have rev4 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h219
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause62 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 5 7 = 1) : False := by
    have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 3 5 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have equation := h219
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause63 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 5 7 = 1) (v4 : P.lt 5 3 7 = true) : False := by
    have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 3 5 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have rev4 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h219
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause64 (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 3 6 = -1) : False := by
    have rev0 := P.sgn_anti 0 6 (by decide)
    have rev1 := P.sgn_anti 3 6 (by decide)
    have equation := h221
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      rev0, v0, rev1, v1] at equation
  have clause65 (v0 : P.sgn 3 6 = 1) (v1 : P.sgn 2 6 = 1) : False := by
    have rev0 := P.sgn_anti 3 6 (by decide)
    have rev1 := P.sgn_anti 2 6 (by decide)
    have equation := h223
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      rev0, v0, rev1, v1] at equation
  have clause66 (v0 : P.lt 1 6 7 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 6 = -1) (v3 : P.lt 6 0 1 = false) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 6 (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have rev3 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
    have equation := h232
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause67 (v0 : P.lt 1 6 7 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 6 = 1) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 6 (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have equation := h232
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause68 (v0 : P.lt 1 6 7 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 6 = -1) (v3 : P.lt 6 0 1 = true) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 6 (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have rev3 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
    have equation := h232
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause69 (v0 : P.lt 1 6 7 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.lt 6 0 2 = true) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 6 (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have rev3 := P.sgn_anti 2 6 (by decide)
    have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have equation := h233
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause70 (v0 : P.lt 1 6 7 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.lt 6 0 2 = false) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 6 (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have rev3 := P.sgn_anti 2 6 (by decide)
    have rev4 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have equation := h233
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause71 (v0 : P.lt 1 6 7 = false) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 1 6 = -1) (v3 : P.lt 6 1 2 = false) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 6 (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have equation := h241
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause72 (v0 : P.lt 1 6 7 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 1 6 = -1) (v3 : P.lt 6 1 2 = true) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 6 (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have equation := h241
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause73 (v0 : P.lt 1 6 7 = true) (v1 : P.sgn 2 6 = -1) (v2 : P.sgn 1 6 = 1) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 6 (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have equation := h241
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause74 (v0 : P.lt 4 6 7 = false) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 4 6 = -1) : False := by
    have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 6 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have equation := h246
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause75 (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 6 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h246
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause76 (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 6 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h246
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause77 (v0 : P.lt 3 5 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 3 6 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have rev4 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h247
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause78 (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 4 5 = true) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have equation := h261
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause79 (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 4 5 = true) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have equation := h261
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause80 (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = 1) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have equation := h261
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause81 (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 5 7 = -1) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have equation := h261
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause82 (v0 : P.lt 5 3 7 = false) (v1 : P.lt 4 6 7 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = 1) (v4 : P.lt 7 4 5 = true) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have rev4 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have equation := h262
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause83 (v0 : P.lt 5 3 7 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = -1) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have equation := h262
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause84 (v0 : P.lt 5 3 7 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = 1) (v4 : P.lt 7 4 5 = false) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have rev4 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have equation := h262
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause85 (v0 : P.lt 5 3 7 = true) (v1 : P.lt 4 6 7 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = -1) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have equation := h262
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause86 (v0 : P.lt 4 6 7 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 4 5 = false) : False := by
    have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have equation := h263
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause87 (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 7 4 5 = true) : False := by
    have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have equation := h263
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex1,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  clear h h92 h95 h96 h97 h136 h139 h140 h141 h151 h153 h155 h160 h161 h169 h178 h179 h185 h187 h189 h197 h205 h212 h219 h221 h223 h232 h233 h241 h246 h247 h261 h262 h263
  have clause88 (v0 : P.lt 5 0 7 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 5 0 3
    · exact clause10 hp v1 v2
    · exact clause51 v2 v4 v0 v3 hp
  have clause89 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 5 0 3
    · exact clause10 hp v2 v3
    · exact clause53 v0 v1 v3 v4 hp v5
  have clause90 (v0 : P.lt 5 2 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 5 2 3
    · exact clause18 hp v2 v3
    · exact clause52 v4 v5 v1 v3 hp v0
  have clause91 (v0 : P.lt 2 5 6 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 5 2 3
    · exact clause18 hp v2 v3
    · exact clause54 v0 v1 v3 v4 hp v5
  have clause92 (v0 : P.lt 4 0 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 0 7
    · exact clause6 v0 v1 hp
    · exact clause28 v2 v3 hp
  have clause93 (v0 : P.lt 0 4 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 0 7
    · exact clause13 v1 hp v2 v3 v4 v5 v0
    · exact clause28 v3 v6 hp
  have clause94 (v0 : P.lt 0 4 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 0 7
    · exact clause14 v1 hp v2 v3 v4 v5 v0
    · exact clause28 v3 v6 hp
  have clause95 (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 4 2 7
    · exact clause7 v0 v1 hp
    · exact clause29 v3 v2 hp
  have clause96 (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 7 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 4 2 7
    · exact clause21 v1 hp v2 v3 v4 v5 v0
    · exact clause29 v6 v3 hp
  have clause97 (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 7 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 4 2 7
    · exact clause22 v1 hp v2 v3 v4 v5 v0
    · exact clause29 v6 v3 hp
  have clause98 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 0 4 6 = true) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
    cases hp : P.lt 0 4 5
    · exact clause1 hp v0 v1
    · exact clause12 v2 v3 v4 hp v5 v0
  have clause99 (v0 : P.lt 0 5 6 = true) (v1 : P.lt 0 4 6 = false) (v2 : P.lt 4 0 6 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) : False := by
    cases hp : P.lt 0 4 5
    · exact clause11 v2 v3 v4 hp v5 v0
    · exact clause0 hp v0 v1
  have clause100 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 0 4 6
    · exact clause93 hp v1 v2 v3 v4 v5 v6
    · exact clause98 v0 hp v1 v3 v4 v5
  have clause101 (v0 : P.lt 0 5 6 = true) (v1 : P.lt 4 0 6 = false) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 0 4 6
    · exact clause99 v0 hp v1 v3 v4 v5
    · exact clause94 hp v1 v2 v3 v4 v5 v6
  have clause102 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 0 6
    · exact clause100 v0 hp v2 v3 v4 v5 v6
    · exact clause92 hp v1 v3 v6
  have clause103 (v0 : P.lt 0 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 6 = 1) (v6 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 0 6
    · exact clause101 v0 hp v2 v3 v4 v5 v6
    · exact clause92 hp v1 v3 v6
  have clause104 (v0 : P.lt 2 5 6 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 2 4 5
    · exact clause3 hp v0 v1
    · exact clause20 v2 v3 v4 hp v5 v0
  have clause105 (v0 : P.lt 2 5 6 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 4 2 6 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 2 4 5
    · exact clause19 v2 v3 v4 hp v5 v0
    · exact clause2 hp v0 v1
  have clause106 (v0 : P.lt 2 5 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 7 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 2 4 6
    · exact clause97 hp v1 v2 v3 v4 v5 v6
    · exact clause104 v0 hp v1 v3 v4 v5
  have clause107 (v0 : P.lt 2 5 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 7 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 2 4 6
    · exact clause105 v0 hp v1 v3 v4 v5
    · exact clause96 hp v1 v2 v3 v4 v5 v6
  have clause108 (v0 : P.lt 2 5 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 2 7 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 4 2 6
    · exact clause106 v0 hp v2 v3 v4 v5 v6
    · exact clause95 hp v1 v3 v6
  have clause109 (v0 : P.lt 2 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 2 7 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 4 2 6
    · exact clause107 v0 hp v2 v3 v4 v5 v6
    · exact clause95 hp v1 v3 v6
  have clause110 (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 4 = -1) : False := by
    cases hp : P.lt 4 0 1
    · exact clause5 hp v1 v2
    · exact clause32 v0 v3 v4 hp
  have clause111 (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 1 2 = true) (v2 : P.lt 4 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 1 4 = -1) : False := by
    cases hp : P.lt 4 0 1
    · exact clause31 v0 v3 v4 hp
    · exact clause4 hp v1 v2
  have clause112 (v0 : P.lt 1 3 4 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 2 4 = -1) : False := by
    cases hp : P.lt 4 1 2
    · exact clause36 v0 v4 v3 hp
    · exact clause111 v0 hp v1 v2 v3
  have clause113 (v0 : P.lt 1 3 4 = true) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 1 4 = -1) (v4 : P.sgn 2 4 = -1) : False := by
    cases hp : P.lt 4 1 2
    · exact clause110 v0 hp v1 v2 v3
    · exact clause38 v0 v4 v3 hp
  have clause114 (v0 : P.lt 1 3 4 = true) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 4 = -1) : False := by
    cases hp : P.lt 4 0 2
    · exact clause35 v0 v1 v2 v3 hp
    · exact clause113 v0 hp v1 v2 v3
  have clause115 (v0 : P.lt 1 3 4 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 1 4 = -1) (v3 : P.sgn 2 4 = -1) : False := by
    cases hp : P.lt 4 0 2
    · exact clause112 v0 hp v1 v2 v3
    · exact clause34 v0 v1 v2 v3 hp
  have clause116 (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 1 4 = 1) (v2 : P.sgn 2 4 = -1) : False := by
    cases hp : P.lt 1 3 4
    · exact clause37 hp v2 v1
    · exact clause33 hp v0 v1
  have clause117 (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 1 4 = -1) (v2 : P.sgn 2 4 = -1) : False := by
    cases hp : P.lt 1 3 4
    · exact clause115 hp v0 v1 v2
    · exact clause114 hp v0 v1 v2
  have clause118 (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = -1) : False := by
    rcases P.sgn_val 1 4 (by decide) with hp | hp
    · exact clause116 v0 hp v1
    · exact clause117 v0 hp v1
  have clause119 (v0 : P.lt 1 6 7 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 6 = -1) : False := by
    cases hp : P.lt 6 0 1
    · exact clause9 hp v1 v2
    · exact clause68 v0 v3 v4 hp
  have clause120 (v0 : P.lt 1 6 7 = false) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 6 = -1) : False := by
    cases hp : P.lt 6 0 1
    · exact clause66 v0 v3 v4 hp
    · exact clause8 hp v1 v2
  have clause121 (v0 : P.lt 1 6 7 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 1 2
    · exact clause71 v0 v4 v3 hp
    · exact clause120 v0 hp v1 v2 v3
  have clause122 (v0 : P.lt 1 6 7 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 1 6 = -1) (v4 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 1 2
    · exact clause119 v0 hp v1 v2 v3
    · exact clause72 v0 v4 v3 hp
  have clause123 (v0 : P.lt 1 6 7 = true) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 0 2
    · exact clause70 v0 v1 v2 v3 hp
    · exact clause122 v0 hp v1 v2 v3
  have clause124 (v0 : P.lt 1 6 7 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 0 2
    · exact clause121 v0 hp v1 v2 v3
    · exact clause69 v0 v1 v2 v3 hp
  have clause125 (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 1 6 = 1) (v2 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 1 6 7
    · exact clause67 hp v0 v1
    · exact clause73 hp v2 v1
  have clause126 (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 1 6 = -1) (v2 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 1 6 7
    · exact clause124 hp v0 v1 v2
    · exact clause123 hp v0 v1 v2
  have clause127 (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 2 6 = -1) : False := by
    rcases P.sgn_val 1 6 (by decide) with hp | hp
    · exact clause125 v0 hp v1
    · exact clause126 v0 hp v1
  have clause128 (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 4 7 = -1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause27 hp v1
    · exact clause118 hp v0
  have clause129 (v0 : P.lt 5 0 7 = false) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause88 v0 hp v1 v3 v4
    · exact clause118 hp v2
  have clause130 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause89 v0 v1 hp v2 v4 v5
    · exact clause118 hp v3
  have clause131 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause102 v0 v1 v2 hp v3 v4 v6
    · exact clause118 hp v5
  have clause132 (v0 : P.lt 0 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 6 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause103 v0 v1 v2 hp v3 v4 v6
    · exact clause118 hp v5
  have clause133 (v0 : P.lt 0 5 6 = true) (v1 : P.lt 5 0 7 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 6 = -1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause15 v1 v2 hp v0
    · exact clause127 hp v3
  have clause134 (v0 : P.lt 0 5 6 = true) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 6 = -1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause16 v1 v2 hp v0
    · exact clause127 hp v3
  have clause135 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 6 = -1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause17 v1 v2 hp v0
    · exact clause127 hp v3
  have clause136 (v0 : P.sgn 2 6 = -1) (v1 : P.sgn 3 6 = -1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause64 hp v1
    · exact clause127 hp v0
  have clause137 (v0 : P.lt 0 5 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 0 7 = false) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause131 v0 v1 v2 v3 hp v4 v6
    · exact clause127 hp v5
  have clause138 (v0 : P.lt 0 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 0 7 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause132 v0 v1 v2 v3 hp v4 v6
    · exact clause127 hp v5
  have clause139 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 5 = -1) (v6 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 0 5 6
    · exact clause130 hp v0 v2 v3 v5 v6
    · exact clause134 hp v1 v2 v4
  have clause140 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 7 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 0 5 6
    · exact clause135 hp v1 v2 v4
    · exact clause138 hp v0 v1 v2 v3 v4 v5
  have clause141 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 7 = false) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 0 5 6
    · exact clause137 hp v0 v1 v2 v3 v4 v5
    · exact clause133 hp v1 v2 v4
  have clause142 (v0 : P.lt 3 5 6 = true) (v1 : P.sgn 0 5 = -1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 5 0 7
    · exact clause129 hp v1 v2 v4 v5
    · exact clause139 v0 hp v1 v2 v3 v4 v5
  have clause143 (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 0 5 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 5 0 7
    · exact clause141 v0 hp v1 v2 v3 v4
    · exact clause140 v0 hp v1 v2 v3 v4
  have clause144 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 5 = -1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 0 5 (by decide) with hp | hp
    · exact clause143 v1 hp v2 v3 v5
    · exact clause142 v0 hp v2 v3 v4 v6
  have clause145 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 2 7 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 2 5 6
    · exact clause23 v1 v3 v4 hp
    · exact clause109 hp v0 v1 v2 v3 v4 v5
  have clause146 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 2 7 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 2 5 6
    · exact clause24 v1 v3 v4 hp
    · exact clause91 hp v0 v2 v3 v5 v6
  have clause147 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 2 7 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 2 5 6
    · exact clause108 hp v0 v1 v2 v3 v4 v5
    · exact clause25 v1 v3 v4 hp
  have clause148 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 5 2 7
    · exact clause90 hp v1 v2 v3 v5 v6
    · exact clause146 v0 hp v2 v3 v4 v5 v6
  have clause149 (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 5 2 7
    · exact clause145 v0 hp v1 v2 v3 v4
    · exact clause147 v0 hp v1 v2 v3 v4
  have clause150 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 4 7 = -1) (v7 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 2 5 (by decide) with hp | hp
    · exact clause149 v1 v3 hp v4 v6
    · exact clause148 v0 v2 v3 hp v4 v5 v7
  have clause151 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 2 4 (by decide) with hp | hp
    · exact clause150 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause128 hp v5
  have clause152 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 2 6 = -1) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 2 4 (by decide) with hp | hp
    · exact clause30 v4 hp
    · exact clause144 v0 v1 hp v2 v3 v4 v5
  have clause153 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 2 6 (by decide) with hp | hp
    · exact clause151 v0 v1 v2 hp v3 v5 v6
    · exact clause136 hp v4
  have clause154 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 3 6 = 1) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 2 6 (by decide) with hp | hp
    · exact clause65 v3 hp
    · exact clause152 v0 v1 hp v2 v4 v5
  have clause155 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = false) (v2 : P.lt 5 3 7 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause74 v1 hp v4
    · exact clause26 v2 v3 hp v0
  have clause158 (v0 : P.lt 3 5 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause77 v0 v1 hp v3 v2
    · exact clause75 v1 hp v3 v2
  have clause159 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause154 v0 v1 v3 hp v4 v6
    · exact clause75 v1 hp v5 v2
  have clause160 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 5 3 7 = false) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = 1) (v7 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause76 v1 hp v6 v3
    · exact clause153 v0 v1 v2 v4 hp v5 v7
  have clause161 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 4 5 = false) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause60 hp v2 v3 v5
    · exact clause155 hp v0 v1 v3 v4
  have clause163 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = 1) (v7 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause61 hp v3 v4 v7 v1
    · exact clause160 hp v0 v1 v2 v4 v5 v6 v7
  have clause164 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 5 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause158 hp v0 v1 v4
    · exact clause62 hp v2 v3 v5
  have clause165 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause158 hp v0 v2 v5
    · exact clause63 hp v3 v4 v6 v1
  have clause167 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 3 5 = -1) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause158 hp v0 v1 v4
    · exact clause159 hp v0 v1 v2 v3 v4 v5
  have clause168 (v0 : P.lt 5 3 7 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause56 v1 hp v2 v0
    · exact clause55 v1 hp v2 v0
  have clause169 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 4 6 = 1) (v6 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause163 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause58 v3 hp v6 v1
  have clause170 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 4 5 = false) (v3 : P.sgn 4 6 = -1) (v4 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause57 v2 hp v4 v1
    · exact clause161 v0 v1 v2 hp v3 v4
  have clause172 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause165 v0 v1 v2 v3 hp v4 v5
    · exact clause164 v0 v2 v3 hp v4 v5
  have clause173 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 4 6 = -1) (v6 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause59 v3 hp v6 v1
    · exact clause167 v0 v2 hp v4 v5 v6
  have clause174 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause39 hp v1 v2 v3
    · exact clause45 hp v2 v3 v0
  have clause175 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 4 6 = 1) (v5 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause42 hp v3 v4
    · exact clause169 v0 v1 hp v2 v3 v4 v5
  have clause176 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause43 hp v2 v3
    · exact clause40 hp v1 v2 v3 v0
  have clause177 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause43 hp v3 v4
    · exact clause172 v0 v1 hp v2 v4 v5
  have clause178 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause43 hp v3 v4
    · exact clause173 v0 v1 hp v2 v3 v4 v5
  have clause179 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause44 hp v2 v3 v0
    · exact clause41 hp v1 v2 v3
  have clause180 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 4 6 (by decide) with hp | hp
    · exact clause48 v1 hp v2 v0
    · exact clause46 v1 hp v2
  have clause181 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 4 6 (by decide) with hp | hp
    · exact clause174 v0 v1 v2 hp
    · exact clause46 v1 hp v2
  have clause182 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 4 6 (by decide) with hp | hp
    · exact clause175 v0 v1 v2 v3 hp v4
    · exact clause49 v2 hp v3 v0
  have clause183 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 4 5 = false) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 4 6 (by decide) with hp | hp
    · exact clause47 v2 hp v3
    · exact clause170 v0 v1 v2 hp v4
  have clause184 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 4 6 (by decide) with hp | hp
    · exact clause179 v0 v1 v2 hp
    · exact clause176 v0 v1 v2 hp
  have clause185 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 4 6 (by decide) with hp | hp
    · exact clause50 v2 hp v3 v0
    · exact clause177 v0 v1 v2 v3 hp v4
  have clause186 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 5 7 = -1) : False := by
    rcases P.sgn_val 4 6 (by decide) with hp | hp
    · exact clause50 v2 hp v3 v0
    · exact clause178 v0 v1 v2 v3 hp v4
  have clause187 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause78 hp v2 v3 v1
    · exact clause85 hp v0 v2 v3
  have clause188 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause79 hp v2 v3 v1
    · exact clause185 v0 hp v1 v2 v3
  have clause189 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause82 hp v0 v2 v3 v1
    · exact clause80 hp v2 v3
  have clause190 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause83 hp v0 v2 v3
    · exact clause168 hp v1 v3
  have clause191 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause84 hp v0 v2 v3 v1
    · exact clause80 hp v2 v3
  have clause192 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause182 v0 hp v1 v2 v3
    · exact clause80 hp v2 v3
  have clause193 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 5 7 = 1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause183 v0 hp v1 v2 v3
    · exact clause80 hp v2 v3
  have clause194 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 5 7 = -1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause186 v0 hp v1 v2 v3
    · exact clause81 hp v2 v3
  have clause195 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = -1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause193 v0 v1 v2 hp
    · exact clause86 v0 v2 hp v1
  have clause196 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause192 v0 v1 v2 hp
    · exact clause87 v0 v2 hp v1
  have clause197 (v0 : P.lt 4 6 7 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause189 v0 v1 v2 hp
    · exact clause187 v0 v1 v2 hp
  have clause198 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = -1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause191 v0 v1 v2 hp
    · exact clause190 v0 v1 v2 hp
  have clause199 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause188 v0 v1 v2 hp
    · exact clause194 v0 v1 v2 hp
  have clause200 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause180 hp v0 v1
    · exact clause181 hp v0 v1
  have clause201 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause184 hp v0 v1
    · exact clause199 hp v0 v1
  have clause202 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause195 hp v0 v1
    · exact clause198 hp v0 v1
  have clause203 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause197 hp v0 v1
    · exact clause196 hp v0 v1
  have clause204 (v0 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 7 4 5
    · exact clause200 hp v0
    · exact clause201 hp v0
  have clause205 (v0 : P.sgn 4 7 = -1) : False := by
    cases hp : P.lt 7 4 5
    · exact clause202 hp v0
    · exact clause203 hp v0
  have clause206  : False := by
    rcases P.sgn_val 4 7 (by decide) with hp | hp
    · exact clause204 hp
    · exact clause205 hp
  exact clause206

theorem seven_vertex_entry_1 : (instances 7)[1]? =
    some ("wedge_3_5_rot1", sevenVertex1) := rfl

end Thrackle

#print axioms Thrackle.seven_vertex_case_1
#print axioms Thrackle.seven_vertex_entry_1
