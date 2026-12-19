import ThrackleFormula.Spec
namespace Thrackle
def sevenVertex0 : Inst := ⟨7, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 0)], [(0, [0, 2, 3, 7])]⟩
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
theorem seven_vertex_case_0 (P : Pattern sevenVertex0) : ¬ Satisfies P := by
  intro h
  have h91 := k2Parity P 0 2 6 1 2 6 7 <|
    h.k2 0 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h92 := k2Parity P 0 3 4 3 4 4 5 <|
    h.k2 0 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h98 := h.k1 1 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have h99 := h.k1 1 (by decide) 0 0 2 7 0 (by decide) (by decide) (by decide)
  have h100 := h.k1 1 (by decide) 0 0 3 7 0 (by decide) (by decide) (by decide)
  have h102 := k2Parity P 1 0 3 0 2 3 4 <|
    h.k2 1 (by decide) 0 3 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h105 := k2Parity P 1 0 6 0 2 6 7 <|
    h.k2 1 (by decide) 0 6 0 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h132 := k2Parity P 2 1 3 0 1 3 4 <|
    h.k2 2 (by decide) 1 3 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h133 := k2Parity P 2 1 4 0 1 4 5 <|
    h.k2 2 (by decide) 1 4 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h134 := k2Parity P 2 1 5 0 1 5 6 <|
    h.k2 2 (by decide) 1 5 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h135 := k2Parity P 2 1 6 0 1 6 7 <|
    h.k2 2 (by decide) 1 6 0 1 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h136 := k2Parity P 2 3 4 3 4 4 5 <|
    h.k2 2 (by decide) 3 4 3 4 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h137 := k2Parity P 2 3 5 3 4 5 6 <|
    h.k2 2 (by decide) 3 5 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h138 := k2Parity P 2 3 6 3 4 6 7 <|
    h.k2 2 (by decide) 3 6 3 4 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h139 := k2Parity P 2 4 5 4 5 5 6 <|
    h.k2 2 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h148 := k2Parity P 3 2 6 1 2 6 7 <|
    h.k2 3 (by decide) 2 6 1 2 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h149 := k2Parity P 3 4 5 4 5 5 6 <|
    h.k2 3 (by decide) 4 5 4 5 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h151 := k2Parity P 3 5 6 5 6 6 7 <|
    h.k2 3 (by decide) 5 6 5 6 6 7 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h152 := h.k1 4 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have h154 := h.k1 4 (by decide) 0 0 3 7 0 (by decide) (by decide) (by decide)
  have h155 := h.k1 4 (by decide) 0 2 3 7 0 (by decide) (by decide) (by decide)
  have h156 := k2Parity P 4 0 1 0 2 0 1 <|
    h.k2 4 (by decide) 0 1 0 2 0 1 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h170 := k2Parity P 4 0 5 2 3 5 6 <|
    h.k2 4 (by decide) 0 5 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h171 := k2Parity P 4 0 6 2 3 6 7 <|
    h.k2 4 (by decide) 0 6 2 3 6 7 (by decide) (by decide) (by decide) (by decide)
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
  have h186 := h.k1 5 (by decide) 0 0 2 3 0 (by decide) (by decide) (by decide)
  have h188 := h.k1 5 (by decide) 0 0 3 7 0 (by decide) (by decide) (by decide)
  have h189 := h.k1 5 (by decide) 0 2 3 7 0 (by decide) (by decide) (by decide)
  have h204 := k2Parity P 5 0 3 2 3 3 4 <|
    h.k2 5 (by decide) 0 3 2 3 3 4 (by decide) (by decide) (by decide) (by decide)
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
  have h221 := h.k1 6 (by decide) 0 0 2 7 0 (by decide) (by decide) (by decide)
  have h223 := h.k1 6 (by decide) 0 2 3 7 0 (by decide) (by decide) (by decide)
  have h239 := k2Parity P 6 0 4 2 3 4 5 <|
    h.k2 6 (by decide) 0 4 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have h240 := k2Parity P 6 0 1 2 7 0 1 <|
    h.k2 6 (by decide) 0 1 2 7 0 1 (by decide) (by decide) (by decide) (by decide)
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
  have clause0 (v0 : P.lt 1 3 6 = true) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 1 3 7 = false) : False := by
    have rev0 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 1 3 6 7 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause1 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 5 6 = true) (v2 : P.lt 2 4 6 = false) : False := by
    have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 2 4 5 6 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause2 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 5 6 = false) (v2 : P.lt 2 4 6 = true) : False := by
    have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 2 6 5 4 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause3 (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 4 0 2 = true) : False := by
    have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 4 2 1 0 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause4 (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 4 2 7 = false) : False := by
    have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 4 2 6 7 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause5 (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.lt 6 0 2 = false) : False := by
    have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 6 0 1 2 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause6 (v0 : P.lt 6 2 3 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 6 2 4 = false) : False := by
    have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
    have equation := P.lt_trans 6 2 3 4 (by decide) (by decide) (by decide)
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2] at equation
  have clause7 (v0 : P.lt 6 0 1 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = -1) : False := by
    have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 0 6 (by decide)
    have equation := h91
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2] at equation
  have clause8 (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) : False := by
    have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 0 5 (by decide)
    have equation := h92
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause9 (v0 : P.lt 5 0 3 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 0 5 = -1) : False := by
    have rev0 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 0 4 (by decide)
    have rev2 := P.sgn_anti 0 5 (by decide)
    have equation := h92
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause10 (v0 : P.sgn 1 3 = -1) : False := by
    have rev0 := P.sgn_anti 1 3 (by decide)
    have equation := h98
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0] at equation
  have clause11 (v0 : P.sgn 1 7 = 1) : False := by
    have rev0 := P.sgn_anti 1 7 (by decide)
    have equation := h99
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0] at equation
  have clause12 (v0 : P.sgn 1 7 = -1) (v1 : P.sgn 1 3 = 1) (v2 : P.lt 1 3 7 = true) : False := by
    have rev0 := P.sgn_anti 1 7 (by decide)
    have rev1 := P.sgn_anti 1 3 (by decide)
    have rev2 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
    have equation := h100
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause13 (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = 1) : False := by
    have rev0 := P.not_lt 4 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 1 3 (by decide)
    have rev3 := P.sgn_anti 1 4 (by decide)
    have equation := h102
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause14 (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.sgn 1 6 = -1) (v3 : P.sgn 1 7 = -1) : False := by
    have rev0 := P.not_lt 6 0 1 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 1 6 (by decide)
    have rev3 := P.sgn_anti 1 7 (by decide)
    have equation := h105
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause15 (v0 : P.lt 4 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 4 = 1) : False := by
    have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 2 4 (by decide)
    have equation := h132
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2] at equation
  have clause16 (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.sgn 2 4 = -1) : False := by
    have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 2 4 (by decide)
    have equation := h132
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2] at equation
  have clause17 (v0 : P.lt 4 0 2 = true) (v1 : P.lt 4 1 2 = true) (v2 : P.sgn 2 4 = 1) : False := by
    have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 2 4 (by decide)
    have equation := h132
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2] at equation
  have clause18 (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
    have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 4 (by decide)
    have rev5 := P.sgn_anti 2 5 (by decide)
    have equation := h133
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause19 (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) : False := by
    have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 4 (by decide)
    have rev5 := P.sgn_anti 2 5 (by decide)
    have equation := h133
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause20 (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) : False := by
    have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 4 (by decide)
    have rev5 := P.sgn_anti 2 5 (by decide)
    have equation := h133
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause21 (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 4 1 2 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) : False := by
    have rev0 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 4 (by decide)
    have rev5 := P.sgn_anti 2 5 (by decide)
    have equation := h133
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause22 (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = 1) : False := by
    have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 5 (by decide)
    have rev5 := P.sgn_anti 2 6 (by decide)
    have equation := h134
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause23 (v0 : P.lt 5 0 2 = false) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
    have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 5 (by decide)
    have rev5 := P.sgn_anti 2 6 (by decide)
    have equation := h134
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause24 (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) : False := by
    have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 5 (by decide)
    have rev5 := P.sgn_anti 2 6 (by decide)
    have equation := h134
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause25 (v0 : P.lt 5 0 2 = true) (v1 : P.lt 6 0 2 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 2 6 = -1) : False := by
    have rev0 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 5 1 2 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 5 (by decide)
    have rev5 := P.sgn_anti 2 6 (by decide)
    have equation := h134
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause26 (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 1 2 = false) (v2 : P.sgn 2 6 = -1) : False := by
    have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 2 6 (by decide)
    have equation := h135
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2] at equation
  have clause27 (v0 : P.lt 6 0 2 = true) (v1 : P.lt 6 1 2 = true) (v2 : P.sgn 2 6 = -1) : False := by
    have rev0 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 1 2 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 2 6 (by decide)
    have equation := h135
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2] at equation
  have clause28 (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = 1) : False := by
    have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 2 5 (by decide)
    have equation := h136
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause29 (v0 : P.lt 5 2 3 = false) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) : False := by
    have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 2 5 (by decide)
    have equation := h136
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause30 (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.lt 2 4 5 = false) (v7 : P.sgn 2 6 = -1) : False := by
    have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 4 (by decide)
    have rev5 := P.sgn_anti 2 5 (by decide)
    have rev6 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev7 := P.sgn_anti 2 6 (by decide)
    have equation := h137
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7] at equation
  have clause31 (v0 : P.lt 5 2 3 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 4 2 6 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.lt 2 4 5 = false) (v6 : P.sgn 2 6 = -1) : False := by
    have rev0 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 4 (by decide)
    have rev4 := P.sgn_anti 2 5 (by decide)
    have rev5 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev6 := P.sgn_anti 2 6 (by decide)
    have equation := h137
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6] at equation
  have clause32 (v0 : P.lt 6 2 3 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 4 2 7 = false) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.lt 2 4 6 = true) : False := by
    have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 4 (by decide)
    have rev5 := P.sgn_anti 2 6 (by decide)
    have rev6 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have equation := h138
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause33 (v0 : P.lt 6 2 3 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 4 2 7 = false) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
    have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 4 (by decide)
    have rev5 := P.sgn_anti 2 6 (by decide)
    have equation := h138
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation
  have clause34 (v0 : P.lt 6 2 3 = true) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 4 2 7 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) : False := by
    have rev0 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 4 (by decide)
    have rev4 := P.sgn_anti 2 6 (by decide)
    have equation := h138
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation
  have clause35 (v0 : P.lt 4 2 6 = false) (v1 : P.sgn 2 4 = -1) (v2 : P.sgn 2 5 = -1) (v3 : P.lt 2 4 5 = true) (v4 : P.sgn 2 6 = 1) (v5 : P.lt 2 4 6 = false) : False := by
    have rev0 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.sgn_anti 2 5 (by decide)
    have rev3 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 6 (by decide)
    have rev5 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have equation := h139
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3, rev4, v4, ← rev5, v5] at equation
  have clause36 (v0 : P.lt 1 3 6 = false) (v1 : P.lt 1 3 7 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 3 6 = 1) : False := by
    have rev0 := P.not_lt 1 3 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 1 3 7 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 1 3 (by decide)
    have rev4 := P.sgn_anti 3 6 (by decide)
    have equation := h148
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4] at equation
  have clause37 (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = true) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 3 6 (by decide)
    have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have equation := h149
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause38 (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 3 6 = -1) (v3 : P.lt 3 5 6 = true) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 3 6 (by decide)
    have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have equation := h151
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause39 (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = -1) : False := by
    have rev0 := P.sgn_anti 0 4 (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have equation := h152
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1] at equation
  have clause40 (v0 : P.sgn 0 4 = -1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 0 2 = true) : False := by
    have rev0 := P.sgn_anti 0 4 (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have equation := h152
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause41 (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = -1) (v2 : P.lt 4 0 2 = false) : False := by
    have rev0 := P.sgn_anti 0 4 (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have equation := h152
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause42 (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 4 7 = -1) : False := by
    have rev0 := P.sgn_anti 0 4 (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have equation := h154
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1] at equation
  have clause43 (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 4 7 = 1) (v2 : P.lt 4 2 7 = true) : False := by
    have rev0 := P.sgn_anti 2 4 (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have equation := h155
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause44 (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = 1) (v2 : P.lt 4 0 2 = true) (v3 : P.sgn 1 4 = -1) (v4 : P.lt 4 1 2 = false) : False := by
    have rev0 := P.sgn_anti 0 4 (by decide)
    have rev1 := P.sgn_anti 2 4 (by decide)
    have rev2 := P.not_lt 4 0 2 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 1 4 (by decide)
    have rev4 := P.not_lt 4 1 2 (by decide) (by decide) (by decide)
    have equation := h156
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause45 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 4 2 6 = false) : False := by
    have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 4 (by decide)
    have rev4 := P.sgn_anti 4 6 (by decide)
    have rev5 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have equation := h170
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5] at equation
  have clause46 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 6 2 4 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 4 6 = -1) (v6 : P.lt 4 2 6 = false) : False := by
    have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 4 (by decide)
    have rev5 := P.sgn_anti 4 6 (by decide)
    have rev6 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have equation := h170
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause47 (v0 : P.lt 2 4 6 = false) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.lt 4 2 6 = false) (v5 : P.sgn 4 7 = 1) (v6 : P.lt 4 2 7 = true) : False := by
    have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 2 4 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have rev4 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev5 := P.sgn_anti 4 7 (by decide)
    have rev6 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have equation := h171
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4, rev5, v5, ← rev6, v6] at equation
  have clause48 (v0 : P.lt 2 4 6 = true) (v1 : P.lt 6 2 4 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 4 6 = -1) (v5 : P.lt 4 2 6 = false) (v6 : P.sgn 4 7 = 1) (v7 : P.lt 4 2 7 = true) : False := by
    have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 4 (by decide)
    have rev4 := P.sgn_anti 4 6 (by decide)
    have rev5 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev6 := P.sgn_anti 4 7 (by decide)
    have rev7 := P.not_lt 4 2 7 (by decide) (by decide) (by decide)
    have equation := h171
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7] at equation
  have clause49 (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = -1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause50 (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause51 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = -1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause52 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = 1) (v4 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have rev4 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause53 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have rev4 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause54 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have equation := h178
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3] at equation
  have clause55 (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause56 (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = 1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause57 (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = -1) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause58 (v0 : P.lt 6 3 4 = false) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause59 (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 4 6 7 = true) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause60 (v0 : P.lt 6 3 4 = true) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 4 6 7 = true) : False := by
    have rev0 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h179
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause61 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause62 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = 1) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause63 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = -1) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  have clause64 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.lt 4 6 7 = false) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause65 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = -1) (v2 : P.sgn 4 7 = -1) (v3 : P.lt 4 6 7 = true) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause66 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 6 = 1) (v2 : P.sgn 4 7 = 1) (v3 : P.lt 4 6 7 = true) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 6 (by decide)
    have rev2 := P.sgn_anti 4 7 (by decide)
    have rev3 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have equation := h185
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause67 (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 3 5 = -1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.lt 5 0 2 = true) (v5 : P.lt 5 2 3 = true) : False := by
    have rev0 := P.sgn_anti 0 5 (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 5 (by decide)
    have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have rev5 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have equation := h186
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4, ← rev5, v5] at equation
  have clause68 (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = -1) (v2 : P.sgn 2 5 = 1) (v3 : P.lt 5 2 3 = true) : False := by
    have rev0 := P.sgn_anti 0 5 (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 2 5 (by decide)
    have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have equation := h186
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause69 (v0 : P.sgn 0 5 = 1) (v1 : P.sgn 3 5 = 1) (v2 : P.lt 5 0 3 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.lt 5 0 2 = false) : False := by
    have rev0 := P.sgn_anti 0 5 (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.not_lt 5 0 3 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 5 (by decide)
    have rev4 := P.not_lt 5 0 2 (by decide) (by decide) (by decide)
    have equation := h186
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause70 (v0 : P.sgn 0 5 = -1) (v1 : P.sgn 5 7 = 1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 3 7 = false) : False := by
    have rev0 := P.sgn_anti 0 5 (by decide)
    have rev1 := P.sgn_anti 5 7 (by decide)
    have rev2 := P.sgn_anti 3 5 (by decide)
    have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h188
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause71 (v0 : P.sgn 2 5 = 1) (v1 : P.sgn 5 7 = 1) (v2 : P.sgn 3 5 = 1) (v3 : P.lt 5 3 7 = false) : False := by
    have rev0 := P.sgn_anti 2 5 (by decide)
    have rev1 := P.sgn_anti 5 7 (by decide)
    have rev2 := P.sgn_anti 3 5 (by decide)
    have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h189
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause72 (v0 : P.lt 2 4 5 = true) (v1 : P.sgn 2 5 = -1) (v2 : P.sgn 3 5 = -1) (v3 : P.lt 5 2 3 = true) : False := by
    have rev0 := P.not_lt 2 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 5 (by decide)
    have rev2 := P.sgn_anti 3 5 (by decide)
    have rev3 := P.not_lt 5 2 3 (by decide) (by decide) (by decide)
    have equation := h204
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause73 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 3 5 = 1) (v2 : P.sgn 5 7 = -1) (v3 : P.lt 5 3 7 = false) : False := by
    have rev0 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 5 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h212
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause74 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 5 7 = 1) (v4 : P.lt 5 3 7 = true) : False := by
    have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 3 5 (by decide)
    have rev3 := P.sgn_anti 5 7 (by decide)
    have rev4 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have equation := h219
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause75 (v0 : P.sgn 0 6 = -1) (v1 : P.sgn 2 6 = 1) (v2 : P.lt 6 0 2 = true) : False := by
    have rev0 := P.sgn_anti 0 6 (by decide)
    have rev1 := P.sgn_anti 2 6 (by decide)
    have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have equation := h221
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause76 (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 2 6 = -1) (v2 : P.lt 6 0 2 = false) : False := by
    have rev0 := P.sgn_anti 0 6 (by decide)
    have rev1 := P.sgn_anti 2 6 (by decide)
    have rev2 := P.not_lt 6 0 2 (by decide) (by decide) (by decide)
    have equation := h221
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause77 (v0 : P.sgn 0 6 = 1) (v1 : P.sgn 2 6 = 1) : False := by
    have rev0 := P.sgn_anti 0 6 (by decide)
    have rev1 := P.sgn_anti 2 6 (by decide)
    have equation := h221
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1] at equation
  have clause78 (v0 : P.sgn 2 6 = -1) (v1 : P.sgn 3 6 = -1) : False := by
    have rev0 := P.sgn_anti 2 6 (by decide)
    have rev1 := P.sgn_anti 3 6 (by decide)
    have equation := h223
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1] at equation
  have clause79 (v0 : P.sgn 2 6 = -1) (v1 : P.sgn 3 6 = 1) (v2 : P.lt 6 2 3 = false) : False := by
    have rev0 := P.sgn_anti 2 6 (by decide)
    have rev1 := P.sgn_anti 3 6 (by decide)
    have rev2 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have equation := h223
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      rev0, v0, rev1, v1, ← rev2, v2] at equation
  have clause80 (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 2 5 6 = false) (v3 : P.lt 3 5 6 = true) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.lt 6 2 3 = true) (v7 : P.sgn 4 6 = -1) (v8 : P.lt 6 2 4 = true) (v9 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 2 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have rev3 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev4 := P.sgn_anti 2 6 (by decide)
    have rev5 := P.sgn_anti 3 6 (by decide)
    have rev6 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev7 := P.sgn_anti 4 6 (by decide)
    have rev8 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
    have rev9 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h239
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6, rev7, v7, ← rev8, v8, ← rev9, v9] at equation
  have clause81 (v0 : P.lt 2 4 6 = true) (v1 : P.lt 2 5 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.lt 6 2 3 = true) (v6 : P.sgn 4 6 = -1) (v7 : P.lt 6 2 4 = true) (v8 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 2 4 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 2 5 6 (by decide) (by decide) (by decide)
    have rev2 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev3 := P.sgn_anti 2 6 (by decide)
    have rev4 := P.sgn_anti 3 6 (by decide)
    have rev5 := P.not_lt 6 2 3 (by decide) (by decide) (by decide)
    have rev6 := P.sgn_anti 4 6 (by decide)
    have rev7 := P.not_lt 6 2 4 (by decide) (by decide) (by decide)
    have rev8 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h239
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, ← rev2, v2, rev3, v3, rev4, v4, ← rev5, v5, rev6, v6, ← rev7, v7, ← rev8, v8] at equation
  have clause82 (v0 : P.lt 1 6 7 = false) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 0 6 = -1) (v3 : P.sgn 1 6 = 1) : False := by
    have rev0 := P.not_lt 1 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 2 6 (by decide)
    have rev2 := P.sgn_anti 0 6 (by decide)
    have rev3 := P.sgn_anti 1 6 (by decide)
    have equation := h240
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, rev3, v3] at equation
  have clause83 (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 3 6 = -1) (v2 : P.sgn 4 6 = -1) (v3 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 6 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h246
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause84 (v0 : P.lt 4 6 7 = true) (v1 : P.sgn 3 6 = 1) (v2 : P.sgn 4 6 = 1) (v3 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 3 6 (by decide)
    have rev2 := P.sgn_anti 4 6 (by decide)
    have rev3 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h246
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause85 (v0 : P.lt 3 5 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 3 6 = -1) (v3 : P.sgn 4 6 = 1) (v4 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 3 6 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have rev4 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h247
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause86 (v0 : P.lt 3 5 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 3 6 = 1) (v3 : P.sgn 4 6 = -1) (v4 : P.lt 6 3 4 = true) : False := by
    have rev0 := P.not_lt 3 5 6 (by decide) (by decide) (by decide)
    have rev1 := P.not_lt 4 6 7 (by decide) (by decide) (by decide)
    have rev2 := P.sgn_anti 3 6 (by decide)
    have rev3 := P.sgn_anti 4 6 (by decide)
    have rev4 := P.not_lt 6 3 4 (by decide) (by decide) (by decide)
    have equation := h247
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, ← rev1, v1, rev2, v2, rev3, v3, ← rev4, v4] at equation
  have clause87 (v0 : P.lt 5 3 7 = false) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 5 7 = 1) (v3 : P.lt 7 4 5 = true) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have rev3 := P.not_lt 7 4 5 (by decide) (by decide) (by decide)
    have equation := h261
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2, ← rev3, v3] at equation
  have clause88 (v0 : P.lt 5 3 7 = true) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 5 7 = -1) : False := by
    have rev0 := P.not_lt 5 3 7 (by decide) (by decide) (by decide)
    have rev1 := P.sgn_anti 4 7 (by decide)
    have rev2 := P.sgn_anti 5 7 (by decide)
    have equation := h261
    simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
      Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, sevenVertex0,
      ← rev0, v0, rev1, v1, rev2, v2] at equation
  clear h h91 h92 h98 h99 h100 h102 h105 h132 h133 h134 h135 h136 h137 h138 h139 h148 h149 h151 h152 h154 h155 h156 h170 h171 h178 h179 h185 h186 h188 h189 h204 h212 h219 h221 h223 h239 h240 h246 h247 h261
  have clause89 (v0 : P.lt 1 3 7 = false) (v1 : P.lt 1 6 7 = true) (v2 : P.lt 6 2 3 = false) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 3 6 = 1) : False := by
    cases hp : P.lt 1 3 6
    · exact clause36 hp v0 v2 v3 v4
    · exact clause0 hp v1 v0
  have clause90 (v0 : P.lt 1 6 7 = true) (v1 : P.lt 6 2 3 = false) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 3 6 = 1) : False := by
    cases hp : P.lt 1 3 7
    · exact clause89 hp v0 v1 v2 v4
    · exact clause12 v3 v2 hp
  have clause91 (v0 : P.lt 6 2 3 = false) (v1 : P.sgn 0 6 = -1) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) : False := by
    cases hp : P.lt 1 6 7
    · exact clause82 hp v5 v1 v4
    · exact clause90 hp v0 v2 v3 v6
  have clause92 (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 1 3 = 1) (v3 : P.sgn 1 4 = 1) : False := by
    cases hp : P.lt 4 0 1
    · exact clause3 hp v0 v1
    · exact clause13 hp v0 v2 v3
  have clause93 (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 1 3 = 1) (v4 : P.sgn 2 4 = 1) : False := by
    rcases P.sgn_val 1 4 (by decide) with hp | hp
    · exact clause92 v0 v1 v3 hp
    · exact clause44 v2 v4 v1 hp v0
  have clause94 (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 3 6 = 1) : False := by
    rcases P.sgn_val 1 6 (by decide) with hp | hp
    · exact clause91 v2 v3 v4 v5 hp v6 v7
    · exact clause14 v0 v1 hp v5
  have clause95 (v0 : P.lt 6 0 1 = true) (v1 : P.lt 6 1 2 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) : False := by
    rcases P.sgn_val 1 7 (by decide) with hp | hp
    · exact clause11 hp
    · exact clause94 v0 v1 v2 v3 v4 hp v5 v6
  have clause96 (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 0 6 = -1) : False := by
    cases hp : P.lt 6 0 1
    · exact clause7 hp v1 v2
    · exact clause5 hp v0 v1
  have clause97 (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 1 3 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 3 6 = 1) : False := by
    cases hp : P.lt 6 0 1
    · exact clause7 hp v1 v3
    · exact clause95 hp v0 v2 v3 v4 v5 v6
  have clause98 (v0 : P.lt 4 1 2 = false) (v1 : P.lt 4 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) : False := by
    rcases P.sgn_val 1 3 (by decide) with hp | hp
    · exact clause93 v0 v1 v2 hp v3
    · exact clause10 hp
  have clause99 (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.sgn 0 6 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) : False := by
    rcases P.sgn_val 1 3 (by decide) with hp | hp
    · exact clause97 v0 v1 v2 v3 hp v4 v5
    · exact clause10 hp
  have clause100 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 2 4 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 5 6
    · exact clause2 v0 hp v1
    · exact clause81 v1 hp v2 v6 v7 v3 v8 v4 v5
  have clause101 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 2 4 = true) (v6 : P.lt 6 3 4 = true) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 5 6
    · exact clause80 v1 v3 hp v2 v7 v8 v4 v9 v5 v6
    · exact clause1 v0 hp v1
  have clause102 (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) : False := by
    cases hp : P.lt 5 0 3
    · exact clause8 hp v1 v2
    · exact clause69 v2 v4 hp v3 v0
  have clause103 (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 0 5 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 3 5 = -1) : False := by
    cases hp : P.lt 5 0 3
    · exact clause9 hp v2 v3
    · exact clause67 v3 v5 hp v4 v0 v1
  have clause104 (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 5 = 1) (v5 : P.sgn 5 7 = 1) : False := by
    rcases P.sgn_val 0 5 (by decide) with hp | hp
    · exact clause102 v0 v2 hp v3 v4
    · exact clause70 hp v5 v4 v1
  have clause105 (v0 : P.lt 5 0 2 = true) (v1 : P.lt 5 2 3 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
    rcases P.sgn_val 0 5 (by decide) with hp | hp
    · exact clause68 hp v4 v3 v1
    · exact clause103 v0 v1 v2 hp v3 v4
  have clause106 (v0 : P.lt 6 0 2 = true) (v1 : P.sgn 2 6 = 1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause77 hp v1
    · exact clause75 hp v1 v0
  have clause107 (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = -1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause76 hp v2 v1
    · exact clause96 v0 v1 hp
  have clause108 (v0 : P.lt 6 1 2 = true) (v1 : P.lt 6 0 2 = false) (v2 : P.sgn 2 6 = 1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause77 hp v2
    · exact clause96 v0 v1 hp
  have clause109 (v0 : P.lt 6 1 2 = false) (v1 : P.lt 6 0 2 = false) (v2 : P.lt 6 2 3 = false) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 3 6 = 1) : False := by
    rcases P.sgn_val 0 6 (by decide) with hp | hp
    · exact clause77 hp v3
    · exact clause99 v0 v1 v2 hp v3 v4
  have clause110 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 5 2 3 = true) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 2 4
    · exact clause6 v3 v4 hp
    · exact clause30 v2 v3 v1 hp v5 v6 v0 v7
  have clause111 (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 4 2 7 = false) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 6 2 4
    · exact clause6 v3 v4 hp
    · exact clause32 v3 v1 hp v2 v5 v6 v0
  have clause112 (v0 : P.lt 4 2 6 = false) (v1 : P.lt 4 2 7 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 6 2 4
    · exact clause6 v2 v3 hp
    · exact clause33 v2 v0 hp v1 v4 v5
  have clause113 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 2 4
    · exact clause6 v3 v4 hp
    · exact clause46 v0 v1 hp v4 v5 v6 v2
  have clause114 (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 4 2 7 = true) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 2 4
    · exact clause6 v3 v4 hp
    · exact clause48 v0 hp v4 v5 v7 v1 v6 v2
  have clause115 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 2 4 6 = true) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 2 4
    · exact clause6 v3 v4 hp
    · exact clause100 v0 v1 v2 v3 hp v4 v5 v6 v7
  have clause116 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 2 4 6 = false) (v2 : P.lt 3 5 6 = true) (v3 : P.lt 4 2 6 = false) (v4 : P.lt 6 2 3 = true) (v5 : P.lt 6 3 4 = true) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 2 4
    · exact clause6 v4 v5 hp
    · exact clause101 v0 v1 v2 v3 v4 hp v5 v6 v7 v8
  have clause117 (v0 : P.lt 5 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False := by
    cases hp : P.lt 5 2 3
    · exact clause28 hp v2 v3
    · exact clause105 v0 hp v1 v3 v4
  have clause118 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = true) (v2 : P.lt 6 2 3 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 5 2 3
    · exact clause29 hp v3 v4
    · exact clause31 hp v2 v1 v3 v4 v0 v5
  have clause119 (v0 : P.lt 2 4 5 = true) (v1 : P.sgn 2 4 = 1) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 5 = -1) : False := by
    cases hp : P.lt 5 2 3
    · exact clause29 hp v1 v2
    · exact clause72 v0 v2 v3 hp
  have clause120 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 5 2 3
    · exact clause29 hp v4 v5
    · exact clause110 v0 v1 hp v2 v3 v4 v5 v6
  have clause121 (v0 : P.lt 5 3 7 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause71 v2 hp v3 v0
    · exact clause73 v1 v3 hp v0
  have clause122 (v0 : P.lt 5 3 7 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause87 v0 v3 hp v1
    · exact clause73 v1 v2 hp v0
  have clause123 (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 3 7 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause104 v0 v1 v3 v4 v5 hp
    · exact clause73 v2 v5 hp v1
  have clause124 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 3 7 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 5 7 (by decide) with hp | hp
    · exact clause74 v0 v2 v3 hp v1
    · exact clause88 v1 v4 hp
  have clause125 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 3 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause121 hp v1 v2 v3
    · exact clause38 hp v3 v4 v0
  have clause128 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 3 5 = 1) (v3 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause122 hp v1 v2 v3
    · exact clause124 v0 hp v1 v2 v3
  have clause129 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 5 = 1) (v6 : P.sgn 3 6 = -1) : False := by
    cases hp : P.lt 5 3 7
    · exact clause123 v1 hp v2 v3 v4 v5
    · exact clause38 hp v5 v6 v0
  have clause130 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 6 = -1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause125 v0 v2 v3 hp v4
    · exact clause37 v1 hp v4 v0
  have clause132 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 6 = -1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause129 v0 v1 v3 v4 v5 hp v6
    · exact clause37 v2 hp v6 v0
  have clause134 (v0 : P.lt 3 5 6 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause128 v0 v2 hp v6
    · exact clause117 v1 v3 v4 v5 hp
  have clause135 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 4 7 = 1) : False := by
    rcases P.sgn_val 3 5 (by decide) with hp | hp
    · exact clause128 v1 v2 hp v5
    · exact clause119 v0 v3 v4 hp
  have clause137 (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 2 3 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 4 2 7
    · exact clause4 v0 v1 hp
    · exact clause34 v2 v0 hp v3 v4
  have clause138 (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 2 7
    · exact clause4 v0 v1 hp
    · exact clause43 v2 v3 hp
  have clause139 (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = 1) : False := by
    cases hp : P.lt 4 2 7
    · exact clause111 v0 v1 hp v2 v3 v4 v5
    · exact clause43 v4 v6 hp
  have clause140 (v0 : P.lt 2 4 6 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 2 7
    · exact clause112 v1 hp v2 v3 v4 v5
    · exact clause47 v0 v3 v4 v7 v1 v6 hp
  have clause141 (v0 : P.lt 2 4 6 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 2 7
    · exact clause112 v1 hp v2 v3 v4 v5
    · exact clause114 v0 v1 hp v2 v3 v4 v6 v7
  have clause142 (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 4 1 2
    · exact clause15 v0 hp v3
    · exact clause18 v0 v2 hp v1 v3 v4
  have clause143 (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 4 1 2
    · exact clause15 v0 hp v3
    · exact clause19 v0 v2 hp v1 v3 v4
  have clause144 (v0 : P.lt 4 0 2 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
    cases hp : P.lt 4 1 2
    · exact clause15 v0 hp v3
    · exact clause20 v0 v2 hp v1 v3 v4
  have clause145 (v0 : P.lt 4 0 2 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 4 1 2
    · exact clause16 v0 hp v3
    · exact clause21 v0 v2 hp v1 v3 v4
  have clause146 (v0 : P.lt 4 0 2 = true) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) : False := by
    cases hp : P.lt 4 1 2
    · exact clause98 hp v0 v1 v2
    · exact clause17 v0 hp v2
  have clause147 (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 4 0 2
    · exact clause41 v2 v3 hp
    · exact clause145 hp v0 v1 v3 v4
  have clause148 (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 4 0 2
    · exact clause142 hp v0 v1 v3 v4
    · exact clause40 v2 v3 hp
  have clause149 (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 4 0 2
    · exact clause142 hp v0 v1 v3 v4
    · exact clause146 hp v2 v3
  have clause150 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 4 0 2
    · exact clause143 hp v0 v1 v3 v4
    · exact clause40 v2 v3 hp
  have clause151 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 4 0 2
    · exact clause143 hp v0 v1 v3 v4
    · exact clause146 hp v2 v3
  have clause152 (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) : False := by
    cases hp : P.lt 4 0 2
    · exact clause144 hp v0 v1 v3 v4
    · exact clause40 v2 v3 hp
  have clause154 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 6
    · exact clause35 v1 v4 v5 v0 v6 hp
    · exact clause113 v0 hp v1 v2 v3 v4 v7
  have clause156 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 6
    · exact clause45 v0 hp v4 v5 v8 v2
    · exact clause115 v0 hp v1 v3 v4 v6 v7 v8
  have clause157 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 6
    · exact clause45 v0 hp v3 v4 v7 v1
    · exact clause139 hp v1 v2 v3 v4 v5 v6
  have clause158 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 3 5 6 = true) (v2 : P.lt 4 2 6 = false) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 6
    · exact clause116 v0 hp v1 v2 v3 v4 v6 v7 v8
    · exact clause113 v0 hp v2 v3 v4 v5 v8
  have clause159 (v0 : P.lt 4 2 6 = false) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 6
    · exact clause140 hp v0 v1 v2 v3 v4 v5 v6
    · exact clause141 hp v0 v1 v2 v3 v4 v5 v6
  have clause160 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 6 1 2
    · exact clause22 v1 v2 v0 hp v3 v4
    · exact clause108 hp v2 v4
  have clause161 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 1 2
    · exact clause23 v1 v2 v0 hp v3 v4
    · exact clause27 v2 hp v4
  have clause162 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = false) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 6 1 2
    · exact clause24 v1 v2 v0 hp v3 v4
    · exact clause108 hp v2 v4
  have clause163 (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 0 2 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 1 2
    · exact clause25 v1 v2 v0 hp v3 v4
    · exact clause27 v2 hp v4
  have clause164 (v0 : P.lt 6 0 2 = false) (v1 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 1 2
    · exact clause26 v0 hp v1
    · exact clause107 hp v0 v1
  have clause165 (v0 : P.lt 6 0 2 = false) (v1 : P.lt 6 2 3 = false) (v2 : P.sgn 2 6 = 1) (v3 : P.sgn 3 6 = 1) : False := by
    cases hp : P.lt 6 1 2
    · exact clause109 hp v0 v1 v2 v3
    · exact clause108 hp v0 v2
  have clause166 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 6 0 2
    · exact clause160 v0 v1 hp v2 v3
    · exact clause106 hp v3
  have clause167 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 2 6 = 1) : False := by
    cases hp : P.lt 6 0 2
    · exact clause162 v0 v1 hp v2 v3
    · exact clause106 hp v3
  have clause168 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 0 2
    · exact clause164 hp v3
    · exact clause161 v0 v1 hp v2 v3
  have clause169 (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = 1) (v3 : P.sgn 2 6 = -1) : False := by
    cases hp : P.lt 6 0 2
    · exact clause164 hp v3
    · exact clause163 v0 v1 hp v2 v3
  have clause170 (v0 : P.lt 6 2 3 = false) (v1 : P.sgn 2 6 = 1) (v2 : P.sgn 3 6 = 1) : False := by
    cases hp : P.lt 6 0 2
    · exact clause165 hp v0 v1 v2
    · exact clause106 hp v1
  have clause171 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 6 = -1) (v5 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause85 hp v0 v4 v5 v1
    · exact clause130 hp v1 v2 v3 v4
  have clause172 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 6 = -1) (v7 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause85 hp v0 v6 v7 v2
    · exact clause132 hp v1 v2 v3 v4 v5 v6
  have clause173 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = 1) (v9 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause86 hp v0 v7 v9 v2
    · exact clause134 hp v1 v3 v4 v5 v6 v8
  have clause174 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause86 hp v1 v6 v8 v2
    · exact clause135 v0 hp v3 v4 v5 v7
  have clause175 (v0 : P.lt 2 4 5 = false) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 4 6 7 = true) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause86 hp v2 v7 v8 v4
    · exact clause156 v0 hp v1 v3 v4 v5 v6 v7 v8
  have clause176 (v0 : P.lt 2 4 5 = true) (v1 : P.lt 4 2 6 = false) (v2 : P.lt 4 6 7 = true) (v3 : P.lt 6 2 3 = true) (v4 : P.lt 6 3 4 = true) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 3 5 6
    · exact clause86 hp v2 v7 v8 v4
    · exact clause158 v0 hp v1 v3 v4 v5 v6 v7 v8
  have clause177 (v0 : P.lt 4 2 6 = true) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = 1) (v10 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 5
    · exact clause118 hp v0 v2 v5 v6 v7
    · exact clause174 hp v1 v3 v4 v5 v6 v8 v9 v10
  have clause178 (v0 : P.lt 4 2 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.lt 7 4 5 = true) (v5 : P.sgn 2 4 = 1) (v6 : P.sgn 2 5 = -1) (v7 : P.sgn 2 6 = -1) (v8 : P.sgn 3 6 = 1) (v9 : P.sgn 4 7 = 1) (v10 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 5
    · exact clause120 hp v0 v2 v3 v5 v6 v7
    · exact clause174 hp v1 v3 v4 v5 v6 v8 v9 v10
  have clause179 (v0 : P.lt 4 2 6 = false) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 5
    · exact clause157 hp v0 v1 v2 v3 v5 v6 v7
    · exact clause154 hp v0 v1 v2 v3 v4 v5 v7
  have clause180 (v0 : P.lt 4 2 6 = false) (v1 : P.lt 4 6 7 = true) (v2 : P.lt 6 2 3 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 2 4 5
    · exact clause175 hp v0 v1 v2 v3 v4 v5 v6 v7
    · exact clause176 hp v0 v1 v2 v3 v4 v5 v6 v7
  have clause181 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 2 6
    · exact clause159 hp v1 v2 v3 v4 v5 v6
    · exact clause137 hp v0 v1 v3 v4
  have clause182 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 2 6 = -1) (v7 : P.sgn 3 6 = 1) (v8 : P.sgn 4 7 = 1) (v9 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 2 6
    · exact clause178 hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
    · exact clause177 hp v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  have clause183 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 2 6
    · exact clause179 hp v1 v2 v3 v4 v5 v6 v7
    · exact clause138 hp v0 v3 v6
  have clause184 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 2 3 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 6 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 2 6
    · exact clause180 hp v0 v1 v2 v3 v4 v5 v7
    · exact clause138 hp v0 v3 v6
  have clause185 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 2 6 = -1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 2 3
    · exact clause79 v5 v6 hp
    · exact clause182 v0 hp v1 v2 v3 v4 v5 v6 v7 v8
  have clause186 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 6 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 2 3
    · exact clause79 v3 v4 hp
    · exact clause184 v0 hp v1 v2 v3 v4 v5 v6
  have clause187 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 6 = 1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 2 3
    · exact clause170 hp v3 v4
    · exact clause181 v0 hp v1 v2 v3 v5 v6
  have clause188 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 2 6 = 1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 2 3
    · exact clause170 hp v4 v5
    · exact clause183 v0 hp v1 v2 v3 v4 v6 v7
  have clause190 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = -1) (v3 : P.sgn 3 6 = -1) : False := by
    rcases P.sgn_val 2 6 (by decide) with hp | hp
    · exact clause167 v0 v1 v2 hp
    · exact clause78 hp v3
  have clause191 (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.sgn 2 5 = 1) : False := by
    rcases P.sgn_val 2 6 (by decide) with hp | hp
    · exact clause166 v0 v1 v2 hp
    · exact clause168 v0 v1 v2 hp
  have clause192 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 3 6 = 1) (v7 : P.sgn 4 7 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 2 6 (by decide) with hp | hp
    · exact clause187 v0 v3 v4 hp v6 v7 v8
    · exact clause169 v1 v2 v5 hp
  have clause194 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 3 6 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 2 6 (by decide) with hp | hp
    · exact clause187 v0 v1 v3 hp v5 v6 v7
    · exact clause185 v0 v1 v2 v3 v4 hp v5 v6 v7
  have clause196 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 3 6 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 2 6 (by decide) with hp | hp
    · exact clause188 v0 v1 v2 v3 hp v4 v5 v6
    · exact clause186 v0 v1 v2 hp v4 v5 v6
  have clause197 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 0 4 = 1) (v5 : P.sgn 2 4 = -1) (v6 : P.sgn 2 5 = 1) (v7 : P.sgn 4 7 = 1) (v8 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause173 v0 v1 v2 v3 v4 v5 v6 hp v7 v8
    · exact clause83 v0 hp v8 v2
  have clause198 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause192 v0 v1 v2 v3 v4 v5 hp v6 v7
    · exact clause83 v0 hp v7 v3
  have clause199 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause194 v0 v1 v2 v3 v4 hp v5 v6
    · exact clause83 v0 hp v6 v1
  have clause200 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause196 v0 v1 v2 v3 hp v4 v5
    · exact clause83 v0 hp v5 v1
  have clause201 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 4 6 = 1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause84 v0 hp v4 v1
    · exact clause171 v0 v1 v2 v3 hp v4
  have clause202 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 6 3 4 = true) (v3 : P.lt 7 4 5 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 4 6 = 1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause84 v0 hp v6 v2
    · exact clause172 v0 v1 v2 v3 v4 v5 hp v6
  have clause203 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 3 4 = true) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 4 6 = 1) : False := by
    rcases P.sgn_val 3 6 (by decide) with hp | hp
    · exact clause84 v0 hp v5 v3
    · exact clause190 v1 v2 v4 hp
  have clause204 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 5 1 2
    · exact clause150 hp v1 v3 v4 v5
    · exact clause198 v0 hp v1 v2 v4 v5 v6 v7
  have clause205 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 5 1 2
    · exact clause151 hp v1 v3 v4 v5
    · exact clause198 v0 hp v1 v2 v4 v5 v6 v7
  have clause206 (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = -1) (v3 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 5 1 2
    · exact clause191 hp v0 v3
    · exact clause147 hp v0 v1 v2 v3
  have clause207 (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = -1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 5 1 2
    · exact clause191 hp v0 v3
    · exact clause148 hp v0 v1 v2 v3
  have clause208 (v0 : P.lt 5 0 2 = false) (v1 : P.sgn 0 4 = 1) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) : False := by
    cases hp : P.lt 5 1 2
    · exact clause191 hp v0 v3
    · exact clause149 hp v0 v1 v2 v3
  have clause209 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 6 3 4 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 5 1 2
    · exact clause203 v0 hp v1 v2 v5 v6
    · exact clause152 hp v1 v3 v4 v5
  have clause211 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 2 4 = 1) (v5 : P.sgn 2 5 = -1) (v6 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 5 0 2
    · exact clause202 v0 hp v1 v2 v3 v5 v6
    · exact clause209 v0 hp v1 v3 v4 v5 v6
  have clause212 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 0 4 = 1) (v4 : P.sgn 2 4 = -1) (v5 : P.sgn 2 5 = 1) (v6 : P.sgn 4 7 = 1) (v7 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 5 0 2
    · exact clause206 hp v3 v4 v5
    · exact clause197 v0 hp v1 v2 v3 v4 v5 v6 v7
  have clause213 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 5 0 2
    · exact clause207 hp v2 v3 v4
    · exact clause204 v0 hp v1 v2 v3 v4 v5 v6
  have clause214 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 0 4 = 1) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 5 0 2
    · exact clause208 hp v2 v3 v4
    · exact clause205 v0 hp v1 v2 v3 v4 v5 v6
  have clause215 (v0 : P.sgn 2 4 = -1) (v1 : P.sgn 4 7 = -1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause42 hp v1
    · exact clause39 hp v0
  have clause216 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 4 = -1) (v4 : P.sgn 2 5 = 1) (v5 : P.sgn 4 7 = 1) (v6 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause212 v0 v1 v2 hp v3 v4 v5 v6
    · exact clause39 hp v3
  have clause217 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 4 = 1) (v4 : P.sgn 2 5 = -1) (v5 : P.sgn 4 7 = -1) (v6 : P.sgn 4 6 = 1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause42 hp v5
    · exact clause211 v0 v1 v2 hp v3 v4 v6
  have clause218 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.sgn 2 4 = 1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 0 4 (by decide) with hp | hp
    · exact clause214 v0 v1 hp v2 v3 v4 v5
    · exact clause213 v0 v1 hp v2 v3 v4 v5
  have clause219 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 2 4 (by decide) with hp | hp
    · exact clause199 v0 v1 v2 hp v3 v4 v5
    · exact clause200 v0 v1 hp v3 v4 v5
  have clause220 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 5 = -1) (v4 : P.sgn 4 7 = -1) (v5 : P.sgn 4 6 = 1) : False := by
    rcases P.sgn_val 2 4 (by decide) with hp | hp
    · exact clause217 v0 v1 v2 hp v3 v4 v5
    · exact clause215 hp v4
  have clause221 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 4 7 = 1) (v5 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 2 4 (by decide) with hp | hp
    · exact clause218 v0 v1 hp v3 v4 v5
    · exact clause216 v0 v1 v2 hp v3 v4 v5
  have clause222 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 7 = 1) (v4 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 2 5 (by decide) with hp | hp
    · exact clause221 v0 v1 v2 hp v3 v4
    · exact clause219 v0 v1 v2 hp v3 v4
  have clause223 (v0 : P.lt 4 6 7 = true) (v1 : P.lt 6 3 4 = true) (v2 : P.lt 7 4 5 = true) (v3 : P.sgn 4 7 = -1) (v4 : P.sgn 4 6 = 1) : False := by
    rcases P.sgn_val 2 5 (by decide) with hp | hp
    · exact clause201 v0 v1 v2 hp v4
    · exact clause220 v0 v1 v2 hp v3 v4
  have clause224 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause52 v0 v1 v2 v3 hp
    · exact clause223 hp v0 v1 v2 v3
  have clause225 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause53 v0 v1 v2 v3 hp
    · exact clause222 hp v0 v1 v2 v3
  have clause226 (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause55 v0 v2 v3 hp
    · exact clause65 v1 v3 v2 hp
  have clause227 (v0 : P.lt 6 3 4 = false) (v1 : P.lt 7 4 5 = true) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause58 v0 v2 v3 hp
    · exact clause66 v1 v3 v2 hp
  have clause228 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = -1) (v3 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause61 v1 v3 v2 hp
    · exact clause59 v0 v2 v3 hp
  have clause229 (v0 : P.lt 6 3 4 = true) (v1 : P.lt 7 4 5 = false) (v2 : P.sgn 4 7 = 1) (v3 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 4 6 7
    · exact clause64 v1 v3 v2 hp
    · exact clause60 v0 v2 v3 hp
  have clause230 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause49 hp v0 v1 v2
    · exact clause228 hp v0 v1 v2
  have clause231 (v0 : P.lt 7 4 5 = false) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause50 hp v0 v1 v2
    · exact clause229 hp v0 v1 v2
  have clause232 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause56 hp v1 v2
    · exact clause224 hp v0 v1 v2
  have clause233 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause57 hp v1 v2
    · exact clause225 hp v0 v1 v2
  have clause234 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 7 = -1) (v2 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause226 hp v0 v1 v2
    · exact clause51 hp v0 v1 v2
  have clause235 (v0 : P.lt 7 4 5 = true) (v1 : P.sgn 4 7 = 1) (v2 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 6 3 4
    · exact clause227 hp v0 v1 v2
    · exact clause54 hp v0 v1 v2
  have clause236 (v0 : P.sgn 4 7 = 1) (v1 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 7 4 5
    · exact clause62 hp v1 v0
    · exact clause233 hp v0 v1
  have clause237 (v0 : P.sgn 4 7 = -1) (v1 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 7 4 5
    · exact clause63 hp v1 v0
    · exact clause232 hp v0 v1
  have clause238 (v0 : P.sgn 4 7 = -1) (v1 : P.sgn 4 6 = -1) : False := by
    cases hp : P.lt 7 4 5
    · exact clause230 hp v0 v1
    · exact clause234 hp v0 v1
  have clause239 (v0 : P.sgn 4 7 = 1) (v1 : P.sgn 4 6 = 1) : False := by
    cases hp : P.lt 7 4 5
    · exact clause231 hp v0 v1
    · exact clause235 hp v0 v1
  have clause240 (v0 : P.sgn 4 6 = 1) : False := by
    rcases P.sgn_val 4 7 (by decide) with hp | hp
    · exact clause239 hp v0
    · exact clause237 hp v0
  have clause241 (v0 : P.sgn 4 6 = -1) : False := by
    rcases P.sgn_val 4 7 (by decide) with hp | hp
    · exact clause236 hp v0
    · exact clause238 hp v0
  have clause242  : False := by
    rcases P.sgn_val 4 6 (by decide) with hp | hp
    · exact clause240 hp
    · exact clause241 hp
  exact clause242

theorem seven_vertex_entry_0 : (instances 7)[0]? =
    some ("wedge_3_5_rot0", sevenVertex0) := rfl

end Thrackle

#print axioms Thrackle.seven_vertex_case_0
#print axioms Thrackle.seven_vertex_entry_0
