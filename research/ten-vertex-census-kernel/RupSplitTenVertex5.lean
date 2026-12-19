import ThrackleFormula.Spec
namespace Thrackle
def tenVertex5 : Inst := ⟨10, #[(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 7)], [(0, [0, 2, 3]), (7, [7, 10, 8])]⟩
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

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

private theorem clause0 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause1 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause2 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause3 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause4 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause5 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause6 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause7 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause8 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause9 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause10 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause11 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause12 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause13 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause14 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause15 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause16 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause17 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause18 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause19 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause20 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause21 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause22 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause23 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause24 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause25 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause26 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause27 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause28 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause29 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause30 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause31 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause32 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause33 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause34 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause35 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause36 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause37 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause38 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause39 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause40 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause41 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause42 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause43 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause44 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = false) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause45 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 0 2 = true) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 0 2 (by decide) (by decide) (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause46 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause47 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1512 := k2Parity P 10 0 8 0 2 8 9 <|
    h.k2 10 (by decide) 0 8 0 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1512
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause48 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause49 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause50 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause51 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause52 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause53 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause54 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause55 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause56 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause57 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause58 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause59 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause60 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause61 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause62 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause63 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause64 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause65 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause66 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause67 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause68 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause69 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause70 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause71 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause72 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause73 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause74 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause75 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause76 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause77 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause78 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause79 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause80 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause81 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause82 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause83 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause84 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause85 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause86 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause87 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause88 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause89 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause90 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause91 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause92 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = false) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause93 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.lt 10 0 1 = true) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have rev6 := P.not_lt 10 0 1 (by decide) (by decide) (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause94 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause95 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) : False := by
  have h1532 := k2Parity P 10 1 8 0 1 8 9 <|
    h.k2 10 (by decide) 1 8 0 1 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 0 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 0 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 0 10 (by decide)
  have rev5 := P.sgn_anti 1 10 (by decide)
  have equation := h1532
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause96 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause97 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause98 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause99 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause100 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause101 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause102 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause103 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause104 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause105 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause106 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause107 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause108 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause109 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause110 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause111 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause112 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause113 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause114 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause115 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause116 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause117 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause118 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause119 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause120 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause121 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause122 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause123 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause124 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause125 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause126 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause127 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause128 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause129 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause130 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause131 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause132 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause133 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause134 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause135 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause136 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause137 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause138 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause139 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause140 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = false) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause141 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) (v6 : P.lt 10 1 2 = true) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have rev6 := P.not_lt 10 1 2 (by decide) (by decide) (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5, ← rev6, v6] at equation

private theorem clause142 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause143 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  have h1537 := k2Parity P 10 2 8 1 2 8 9 <|
    h.k2 10 (by decide) 2 8 1 2 8 9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have rev0 := P.not_lt 1 8 10 (by decide) (by decide) (by decide)
  have rev1 := P.not_lt 1 9 10 (by decide) (by decide) (by decide)
  have rev2 := P.not_lt 2 8 10 (by decide) (by decide) (by decide)
  have rev3 := P.not_lt 2 9 10 (by decide) (by decide) (by decide)
  have rev4 := P.sgn_anti 1 10 (by decide)
  have rev5 := P.sgn_anti 2 10 (by decide)
  have equation := h1537
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item,
    Inst.isAt, Inst.indep, Inst.touches, Inst.tail, Inst.head, tenVertex5,
    ← rev0, v0, ← rev1, v1, ← rev2, v2, ← rev3, v3, rev4, v4, rev5, v5] at equation

private theorem clause144 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause96 P h hp v2 v3 v4 v6 v7
  · exact clause78 P h v0 v1 hp v2 v5 v6

private theorem clause145 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause0 P h hp v0 v2 v3 v4 v6
  · exact clause144 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause146 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause66 P h hp v0 v1 v2 v5 v6
  · exact clause36 P h hp v0 v3 v4 v5 v7

private theorem clause147 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause145 P h hp v1 v2 v3 v4 v5 v6
  · exact clause146 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause148 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause96 P h hp v0 v1 v2 v4 v5
  · exact clause147 P h hp v0 v1 v2 v3 v4 v5

private theorem clause149 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause64 P h v0 v1 hp v2 v5 v6
  · exact clause132 P h hp v2 v3 v4 v6 v7

private theorem clause150 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause148 P h hp v2 v3 v4 v5 v6
  · exact clause149 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause151 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause0 P h v0 hp v1 v2 v3 v5
  · exact clause150 P h v0 hp v1 v2 v3 v4 v5

private theorem clause152 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause76 P h v0 hp v1 v2 v5 v6
  · exact clause36 P h v0 hp v3 v4 v5 v7

private theorem clause153 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause152 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause132 P h hp v1 v2 v3 v5 v6

private theorem clause154 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause151 P h hp v1 v2 v3 v4 v5
  · exact clause153 P h hp v0 v1 v2 v3 v4 v5

private theorem clause155 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause148 P h hp v0 v1 v2 v3 v4
  · exact clause154 P h hp v0 v1 v2 v3 v4

private theorem clause156 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause48 P h v0 v1 v2 hp v5 v6
  · exact clause114 P h v2 hp v3 v4 v6 v7

private theorem clause157 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause156 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause30 P h hp v0 v2 v3 v4 v6

private theorem clause158 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause155 P h hp v2 v3 v4 v5
  · exact clause157 P h v0 v1 hp v2 v3 v4 v5

private theorem clause159 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause126 P h v2 hp v3 v4 v6 v7
  · exact clause58 P h v0 v1 v2 hp v5 v6

private theorem clause160 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause159 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause30 P h hp v0 v2 v3 v4 v6

private theorem clause161 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause158 P h v0 hp v2 v3 v4 v5
  · exact clause160 P h v0 hp v1 v2 v3 v4 v5

private theorem clause162 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause155 P h hp v1 v2 v3 v4
  · exact clause161 P h v0 hp v1 v2 v3 v4

private theorem clause163 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause18 P h hp v0 v3 v4 v5 v7
  · exact clause94 P h hp v0 v1 v2 v5 v6

private theorem clause164 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause114 P h hp v1 v2 v3 v5 v6
  · exact clause163 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause165 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause162 P h hp v2 v3 v4 v5
  · exact clause164 P h hp v0 v1 v2 v3 v4 v5

private theorem clause166 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause155 P h hp v1 v2 v3 v4
  · exact clause165 P h v0 hp v1 v2 v3 v4

private theorem clause167 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause84 P h v0 v1 hp v2 v5 v6
  · exact clause126 P h hp v2 v3 v4 v6 v7

private theorem clause168 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause18 P h hp v0 v2 v3 v4 v6
  · exact clause167 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause169 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause168 P h v0 hp v1 v2 v3 v4 v5
  · exact clause166 P h hp v2 v3 v4 v5

private theorem clause170 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause162 P h hp v1 v2 v3 v4
  · exact clause169 P h hp v0 v1 v2 v3 v4

private theorem clause171 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause155 P h hp v0 v1 v2 v3
  · exact clause170 P h hp v0 v1 v2 v3

private theorem clause172 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause16 P h v0 v1 hp v4 v5 v7
  · exact clause106 P h v2 v3 hp v4 v6 v7

private theorem clause173 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause172 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause84 P h hp v0 v1 v2 v4 v5

private theorem clause174 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause171 P h hp v3 v4 v5
  · exact clause173 P h v0 v1 v2 hp v3 v4 v5

private theorem clause175 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause48 P h hp v0 v1 v2 v5 v6
  · exact clause28 P h hp v0 v3 v4 v5 v7

private theorem clause176 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause175 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause106 P h v1 v2 hp v3 v5 v6

private theorem clause177 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause176 P h hp v0 v1 v2 v3 v4 v5
  · exact clause174 P h hp v0 v1 v3 v4 v5

private theorem clause178 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause171 P h hp v2 v3 v4
  · exact clause177 P h v0 v1 hp v2 v3 v4

private theorem clause179 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause112 P h v2 v3 hp v4 v6 v7
  · exact clause46 P h v0 v1 hp v4 v5 v7

private theorem clause180 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause76 P h v0 hp v1 v2 v4 v5
  · exact clause179 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause181 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause178 P h v1 hp v3 v4 v5
  · exact clause180 P h v0 v1 hp v2 v3 v4 v5

private theorem clause182 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause171 P h hp v2 v3 v4
  · exact clause181 P h v0 v1 hp v2 v3 v4

private theorem clause183 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause10 P h v0 hp v3 v4 v5 v7
  · exact clause64 P h v0 hp v1 v2 v5 v6

private theorem clause184 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause112 P h v1 v2 hp v3 v5 v6
  · exact clause183 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause185 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause184 P h hp v0 v1 v2 v3 v4 v5
  · exact clause182 P h hp v0 v3 v4 v5

private theorem clause186 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause178 P h v0 hp v2 v3 v4
  · exact clause185 P h v0 hp v1 v2 v3 v4

private theorem clause187 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause171 P h hp v1 v2 v3
  · exact clause186 P h v0 hp v1 v2 v3

private theorem clause188 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause66 P h v0 v1 v2 hp v5 v6
  · exact clause142 P h v2 hp v3 v4 v6 v7

private theorem clause189 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause16 P h v0 v1 hp v3 v4 v6
  · exact clause188 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause190 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause187 P h hp v3 v4 v5
  · exact clause189 P h v0 v1 hp v2 v3 v4 v5

private theorem clause191 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause171 P h hp v2 v3 v4
  · exact clause190 P h v0 v1 hp v2 v3 v4

private theorem clause192 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause124 P h v2 hp v3 v4 v6 v7
  · exact clause94 P h v0 v1 v2 hp v5 v6

private theorem clause193 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause192 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause46 P h v0 v1 hp v3 v4 v6

private theorem clause194 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause191 P h hp v0 v3 v4 v5
  · exact clause193 P h hp v0 v1 v2 v3 v4 v5

private theorem clause195 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause187 P h hp v2 v3 v4
  · exact clause194 P h v0 hp v1 v2 v3 v4

private theorem clause196 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause171 P h hp v1 v2 v3
  · exact clause195 P h v0 hp v1 v2 v3

private theorem clause197 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause10 P h hp v0 v3 v4 v5 v7
  · exact clause78 P h hp v0 v1 v2 v5 v6

private theorem clause198 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause124 P h v1 v2 hp v3 v5 v6
  · exact clause197 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause199 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause198 P h hp v0 v1 v2 v3 v4 v5
  · exact clause196 P h hp v3 v4 v5

private theorem clause200 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause187 P h hp v2 v3 v4
  · exact clause199 P h hp v0 v1 v2 v3 v4

private theorem clause201 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause171 P h hp v1 v2 v3
  · exact clause200 P h v0 hp v1 v2 v3

private theorem clause202 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause28 P h v0 v1 hp v4 v5 v7
  · exact clause142 P h v2 v3 hp v4 v6 v7

private theorem clause203 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause58 P h hp v0 v1 v2 v4 v5
  · exact clause202 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause204 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause201 P h hp v3 v4 v5
  · exact clause203 P h v0 v1 hp v2 v3 v4 v5

private theorem clause205 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause204 P h hp v0 v1 v2 v3 v4
  · exact clause196 P h hp v2 v3 v4

private theorem clause206 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = true) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause187 P h hp v1 v2 v3
  · exact clause205 P h hp v0 v1 v2 v3

private theorem clause207 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.sgn 1 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause171 P h hp v0 v1 v2
  · exact clause206 P h hp v0 v1 v2

private theorem clause208 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause82 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause83 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause209 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause112 P h hp v2 v3 v4 v6 v7
  · exact clause208 P h v0 v1 hp v2 v5 v6

private theorem clause210 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause209 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause207 P h hp v5 v6

private theorem clause211 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause74 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause75 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause212 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause211 P h v0 v1 hp v2 v5 v6
  · exact clause124 P h hp v2 v3 v4 v6 v7

private theorem clause213 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause212 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause210 P h v0 v1 hp v2 v3 v5 v6

private theorem clause214 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause213 P h v0 v1 v2 v3 hp v4 v5
  · exact clause207 P h hp v4 v5

private theorem clause215 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause40 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause41 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause216 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause214 P h v0 hp v1 v2 v4 v5
  · exact clause215 P h v0 hp v1 v2 v3 v5

private theorem clause217 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause216 P h v0 v1 v2 hp v3 v4
  · exact clause207 P h hp v3 v4

private theorem clause218 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause88 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause89 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause219 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause96 P h v2 hp v3 v4 v6 v7
  · exact clause218 P h v0 v1 v2 hp v5 v6

private theorem clause220 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause219 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause217 P h v0 v3 hp v5 v6

private theorem clause221 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause220 P h v0 v1 v2 v3 hp v4 v5
  · exact clause207 P h hp v4 v5

private theorem clause222 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause92 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause93 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause223 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause222 P h v0 v1 v2 hp v5 v6
  · exact clause132 P h v2 hp v3 v4 v6 v7

private theorem clause224 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause221 P h v0 v1 hp v2 v5 v6
  · exact clause223 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause225 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause224 P h v0 v1 v2 hp v3 v4 v5
  · exact clause217 P h v0 v2 hp v4 v5

private theorem clause226 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause225 P h v0 v1 v2 hp v3 v4
  · exact clause207 P h hp v3 v4

private theorem clause227 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause26 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause27 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause228 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause227 P h v0 hp v1 v2 v3 v5
  · exact clause226 P h v0 hp v1 v4 v5

private theorem clause229 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause228 P h v0 v1 hp v2 v3 v4
  · exact clause217 P h v0 v1 hp v3 v4

private theorem clause230 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause229 P h v0 v1 hp v2 v3
  · exact clause207 P h hp v2 v3

private theorem clause231 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause56 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause57 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause232 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause231 P h hp v0 v1 v2 v4 v5
  · exact clause230 P h hp v3 v5 v6

private theorem clause233 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause232 P h v0 v1 hp v2 v4 v5 v6
  · exact clause132 P h v1 hp v2 v3 v5 v6

private theorem clause234 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause233 P h v0 v1 v2 v3 hp v4 v5
  · exact clause207 P h hp v4 v5

private theorem clause235 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause52 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause53 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause236 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause96 P h v2 hp v3 v4 v6 v7
  · exact clause235 P h v0 v1 v2 hp v5 v6

private theorem clause237 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause236 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause234 P h v1 hp v2 v3 v5 v6

private theorem clause238 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause237 P h hp v0 v1 v2 v3 v4 v5
  · exact clause230 P h hp v1 v4 v5

private theorem clause239 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause238 P h v0 v1 v2 hp v3 v4
  · exact clause207 P h hp v3 v4

private theorem clause240 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause4 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause5 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause241 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause239 P h v1 v2 hp v4 v5
  · exact clause240 P h v0 v1 v2 hp v3 v5

private theorem clause242 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause241 P h hp v0 v1 v2 v3 v4
  · exact clause230 P h hp v1 v3 v4

private theorem clause243 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause242 P h v0 v1 hp v2 v3
  · exact clause207 P h hp v2 v3

private theorem clause244 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause70 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause71 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause245 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause243 P h hp v3 v5 v6
  · exact clause244 P h v0 hp v1 v2 v4 v5

private theorem clause246 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause245 P h hp v0 v1 v2 v4 v5 v6
  · exact clause217 P h hp v2 v3 v5 v6

private theorem clause247 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause112 P h hp v0 v1 v2 v4 v5
  · exact clause246 P h hp v0 v1 v2 v3 v4 v5

private theorem clause248 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause247 P h v0 v1 v2 hp v3 v4
  · exact clause207 P h hp v3 v4

private theorem clause249 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause62 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause63 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause250 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause249 P h v0 v1 hp v2 v5 v6
  · exact clause124 P h hp v2 v3 v4 v6 v7

private theorem clause251 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause250 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause248 P h hp v2 v3 v5 v6

private theorem clause252 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause243 P h hp v1 v4 v5
  · exact clause251 P h v0 hp v1 v2 v3 v4 v5

private theorem clause253 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause252 P h hp v0 v1 v2 v3 v4
  · exact clause230 P h hp v0 v3 v4

private theorem clause254 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause253 P h v0 v1 hp v2 v3
  · exact clause207 P h hp v2 v3

private theorem clause255 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause14 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause15 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause256 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause255 P h v0 v1 v2 hp v3 v5
  · exact clause254 P h v2 hp v4 v5

private theorem clause257 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause243 P h hp v1 v3 v4
  · exact clause256 P h v0 hp v1 v2 v3 v4

private theorem clause258 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause257 P h hp v0 v1 v2 v3
  · exact clause230 P h hp v0 v2 v3

private theorem clause259 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.sgn 1 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause258 P h v0 hp v1 v2
  · exact clause207 P h hp v1 v2

private theorem clause260 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause62 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause63 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause261 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause260 P h v0 v1 hp v2 v5 v6
  · exact clause126 P h hp v2 v3 v4 v6 v7

private theorem clause262 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v5 v6
  · exact clause261 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause263 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause262 P h v0 v1 v2 v3 hp v4 v5
  · exact clause207 P h hp v4 v5

private theorem clause264 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause70 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause71 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause265 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause114 P h hp v2 v3 v4 v6 v7
  · exact clause264 P h v0 v1 hp v2 v5 v6

private theorem clause266 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause263 P h v0 v1 hp v3 v5 v6
  · exact clause265 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause267 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v4 v5
  · exact clause266 P h v0 v1 hp v2 v3 v4 v5

private theorem clause268 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause267 P h v0 v1 v2 hp v3 v4
  · exact clause207 P h hp v3 v4

private theorem clause269 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause44 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause45 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause270 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause268 P h hp v0 v2 v4 v5
  · exact clause269 P h hp v0 v1 v2 v3 v5

private theorem clause271 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v3 v4
  · exact clause270 P h v0 hp v1 v2 v3 v4

private theorem clause272 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause271 P h v0 v1 hp v2 v3
  · exact clause171 P h v1 hp v2 v3

private theorem clause273 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause82 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause83 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause274 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause126 P h v2 hp v3 v4 v6 v7
  · exact clause273 P h v0 v1 v2 hp v5 v6

private theorem clause275 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause274 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause272 P h hp v3 v5 v6

private theorem clause276 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v4 v5
  · exact clause275 P h v0 v1 hp v2 v3 v4 v5

private theorem clause277 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause276 P h v0 v1 v2 hp v3 v4
  · exact clause207 P h hp v3 v4

private theorem clause278 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause74 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause75 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause279 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause278 P h v0 v1 v2 hp v5 v6
  · exact clause114 P h v2 hp v3 v4 v6 v7

private theorem clause280 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause279 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause277 P h v0 hp v3 v5 v6

private theorem clause281 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause280 P h v0 hp v1 v2 v3 v4 v5
  · exact clause272 P h hp v2 v4 v5

private theorem clause282 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v3 v4
  · exact clause281 P h v0 hp v1 v2 v3 v4

private theorem clause283 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause282 P h v0 v1 hp v2 v3
  · exact clause171 P h v1 hp v2 v3

private theorem clause284 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause8 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause9 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause285 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause284 P h hp v0 v1 v2 v3 v5
  · exact clause283 P h hp v2 v4 v5

private theorem clause286 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause285 P h hp v0 v1 v2 v3 v4
  · exact clause272 P h hp v1 v3 v4

private theorem clause287 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v2 v3
  · exact clause286 P h hp v0 v1 v2 v3

private theorem clause288 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = false) (v1 : P.sgn 1 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause287 P h v0 hp v1 v2
  · exact clause171 P h v0 hp v1 v2

private theorem clause289 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause56 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause57 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause290 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause106 P h hp v2 v3 v4 v6 v7
  · exact clause289 P h v0 v1 hp v2 v5 v6

private theorem clause291 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause288 P h hp v5 v6
  · exact clause290 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause292 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause243 P h v1 hp v4 v5
  · exact clause291 P h v0 v1 v2 hp v3 v4 v5

private theorem clause293 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause292 P h v0 v1 v2 hp v3 v4
  · exact clause207 P h hp v3 v4

private theorem clause294 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause52 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause53 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause295 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause294 P h v0 v1 hp v2 v5 v6
  · exact clause142 P h hp v2 v3 v4 v6 v7

private theorem clause296 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause293 P h v0 v1 hp v5 v6
  · exact clause295 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause297 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause288 P h hp v4 v5
  · exact clause296 P h v0 v1 v2 hp v3 v4 v5

private theorem clause298 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v3 v4
  · exact clause297 P h v0 v1 hp v2 v3 v4

private theorem clause299 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause298 P h v0 v1 hp v2 v3
  · exact clause207 P h hp v2 v3

private theorem clause300 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause22 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause23 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause301 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause299 P h v0 hp v4 v5
  · exact clause300 P h v0 hp v1 v2 v3 v5

private theorem clause302 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause288 P h hp v3 v4
  · exact clause301 P h v0 v1 hp v2 v3 v4

private theorem clause303 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v2 v3
  · exact clause302 P h v0 hp v1 v2 v3

private theorem clause304 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.sgn 1 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause303 P h v0 hp v1 v2
  · exact clause207 P h hp v1 v2

private theorem clause305 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause88 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause89 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause306 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause305 P h v0 v1 hp v2 v5 v6
  · exact clause142 P h hp v2 v3 v4 v6 v7

private theorem clause307 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause304 P h hp v5 v6
  · exact clause306 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause308 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause288 P h hp v4 v5
  · exact clause307 P h v0 v1 v2 hp v3 v4 v5

private theorem clause309 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v3 v4
  · exact clause308 P h v0 v1 hp v2 v3 v4

private theorem clause310 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause309 P h v0 v1 hp v2 v3
  · exact clause207 P h hp v2 v3

private theorem clause311 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause92 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause93 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause312 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause106 P h hp v2 v3 v4 v6 v7
  · exact clause311 P h v0 v1 hp v2 v5 v6

private theorem clause313 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause312 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause310 P h v1 hp v5 v6

private theorem clause314 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause304 P h hp v4 v5
  · exact clause313 P h hp v0 v1 v2 v3 v4 v5

private theorem clause315 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause288 P h hp v3 v4
  · exact clause314 P h v0 v1 hp v2 v3 v4

private theorem clause316 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v2 v3
  · exact clause315 P h v0 hp v1 v2 v3

private theorem clause317 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.sgn 1 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause316 P h v0 hp v1 v2
  · exact clause207 P h hp v1 v2

private theorem clause318 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause34 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause35 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause319 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause318 P h v0 hp v1 v2 v3 v5
  · exact clause317 P h hp v4 v5

private theorem clause320 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause304 P h hp v3 v4
  · exact clause319 P h hp v0 v1 v2 v3 v4

private theorem clause321 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause288 P h hp v2 v3
  · exact clause320 P h v0 hp v1 v2 v3

private theorem clause322 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.sgn 1 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause259 P h hp v1 v2
  · exact clause321 P h hp v0 v1 v2

private theorem clause323 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.sgn 1 10 = -1) (v1 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause322 P h hp v0 v1
  · exact clause207 P h hp v0 v1

private theorem clause324 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause34 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause35 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause325 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause130 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause131 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause326 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause325 P h v0 v1 v2 v3 hp v4
  · exact clause323 P h hp v4

private theorem clause327 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause80 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause81 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause328 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause324 P h v0 v1 v4 v5 hp v7
  · exact clause327 P h v0 v1 v2 v3 hp v6

private theorem clause329 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause326 P h v2 hp v3 v4 v6
  · exact clause328 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause330 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause329 P h v0 v1 v2 v3 v4 hp v5
  · exact clause323 P h hp v5

private theorem clause331 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause118 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause119 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause332 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause331 P h v0 v1 v2 v3 hp v4
  · exact clause323 P h hp v4

private theorem clause333 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause72 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause73 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause334 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause333 P h v0 v1 v2 hp v5 v6
  · exact clause332 P h v2 hp v3 v4 v7

private theorem clause335 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause334 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause330 P h v0 v1 hp v2 v3 v6

private theorem clause336 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause324 P h v0 v1 v2 v3 hp v5
  · exact clause335 P h v0 v1 v2 v3 hp v4 v5

private theorem clause337 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause336 P h v0 v1 v2 v3 hp v4
  · exact clause323 P h hp v4

private theorem clause338 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause100 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause101 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause339 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause338 P h hp v2 v3 v4 v6 v7
  · exact clause79 P h v0 v1 hp v2 v5 v6

private theorem clause340 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause339 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause28 P h v0 v1 v3 v4 hp v6

private theorem clause341 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause340 P h v0 v1 v2 hp v3 v4 v5
  · exact clause337 P h v0 v1 hp v3 v5

private theorem clause342 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause341 P h v0 v1 v2 v3 hp v4
  · exact clause323 P h hp v4

private theorem clause343 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause136 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause137 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause344 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause77 P h v0 v1 hp v2 v5 v6
  · exact clause343 P h hp v2 v3 v4 v6 v7

private theorem clause345 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause344 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause28 P h v0 v1 v3 v4 hp v6

private theorem clause346 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause342 P h v0 v1 hp v3 v5
  · exact clause345 P h v0 v1 hp v2 v3 v4 v5

private theorem clause347 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause346 P h v0 v1 hp v2 v3 v4
  · exact clause337 P h v0 v1 hp v2 v4

private theorem clause348 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause347 P h v0 v1 v2 hp v3
  · exact clause323 P h hp v3

private theorem clause349 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause26 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause27 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause350 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause349 P h v0 v1 v2 hp v3 v4
  · exact clause348 P h v0 v1 hp v4

private theorem clause351 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause80 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause81 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause352 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause110 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause111 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause353 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause352 P h hp v2 v3 v4 v6 v7
  · exact clause351 P h v0 v1 hp v2 v5 v6

private theorem clause354 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause350 P h v0 v1 v3 hp v6
  · exact clause353 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause355 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause354 P h v0 v1 v2 v3 hp v4 v5
  · exact clause348 P h v0 v1 hp v5

private theorem clause356 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause355 P h v0 v1 v2 v3 hp v4
  · exact clause323 P h hp v4

private theorem clause357 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause140 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause141 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause358 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause77 P h v0 v1 hp v2 v5 v6
  · exact clause357 P h hp v2 v3 v4 v6 v7

private theorem clause359 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause358 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause30 P h v0 v1 v3 v4 hp v6

private theorem clause360 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause356 P h v0 v1 v2 hp v5
  · exact clause359 P h v0 v1 v2 hp v3 v4 v5

private theorem clause361 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause360 P h v0 v1 v2 hp v3 v4
  · exact clause348 P h v0 v1 hp v4

private theorem clause362 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause361 P h v0 v1 v2 hp v3
  · exact clause323 P h hp v3

private theorem clause363 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause104 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause105 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause364 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause363 P h hp v2 v3 v4 v6 v7
  · exact clause79 P h v0 v1 hp v2 v5 v6

private theorem clause365 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause350 P h v0 v1 hp v4 v6
  · exact clause364 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause366 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause365 P h v0 v1 hp v2 v3 v4 v5
  · exact clause362 P h v0 v1 hp v5

private theorem clause367 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause366 P h v0 v1 hp v2 v3 v4
  · exact clause348 P h v0 v1 hp v4

private theorem clause368 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause367 P h v0 v1 v2 hp v3
  · exact clause323 P h hp v3

private theorem clause369 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause72 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause73 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause370 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause122 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause123 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause371 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause369 P h v0 v1 hp v2 v5 v6
  · exact clause370 P h hp v2 v3 v4 v6 v7

private theorem clause372 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause371 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause30 P h v0 v1 hp v3 v4 v6

private theorem clause373 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause368 P h v0 v1 hp v5
  · exact clause372 P h v0 v1 v2 v3 hp v4 v5

private theorem clause374 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause373 P h v0 v1 hp v2 v3 v4
  · exact clause362 P h v0 v1 hp v4

private theorem clause375 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause374 P h v0 v1 hp v2 v3
  · exact clause348 P h v0 v1 hp v3

private theorem clause376 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause375 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause377 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause54 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause55 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause378 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause100 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause101 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause379 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause378 P h hp v2 v3 v4 v6 v7
  · exact clause377 P h v0 v1 hp v2 v5 v6

private theorem clause380 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause0 P h v0 v1 v3 hp v4 v6
  · exact clause379 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause381 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause380 P h hp v0 v1 v2 v3 v4 v5
  · exact clause376 P h hp v0 v5

private theorem clause382 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause381 P h v0 v1 v2 v3 hp v4
  · exact clause323 P h hp v4

private theorem clause383 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause104 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause105 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause384 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause383 P h v2 v3 v4 hp v6 v7
  · exact clause10 P h v0 v1 v4 hp v5 v7

private theorem clause385 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause384 P h v0 v1 hp v2 v3 v4 v5 v6
  · exact clause377 P h v0 v1 hp v2 v4 v5

private theorem clause386 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause382 P h v1 v2 hp v3 v5
  · exact clause385 P h v0 v1 v2 hp v3 v4 v5

private theorem clause387 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause386 P h hp v0 v1 v2 v3 v4
  · exact clause376 P h hp v0 v4

private theorem clause388 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause387 P h v0 v1 v2 hp v3
  · exact clause207 P h v2 hp v3

private theorem clause389 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause50 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause51 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause390 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause140 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause141 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause391 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause389 P h v0 v1 hp v2 v5 v6
  · exact clause390 P h hp v2 v3 v4 v6 v7

private theorem clause392 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause0 P h v0 v1 hp v3 v4 v6
  · exact clause391 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause393 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause388 P h v1 hp v3 v5
  · exact clause392 P h v0 v1 hp v2 v3 v4 v5

private theorem clause394 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause393 P h hp v0 v1 v2 v3 v4
  · exact clause376 P h hp v0 v4

private theorem clause395 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause394 P h v0 v1 v2 hp v3
  · exact clause288 P h v1 hp v3

private theorem clause396 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause136 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause137 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause397 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause396 P h v2 v3 hp v4 v6 v7
  · exact clause10 P h v0 v1 hp v4 v5 v7

private theorem clause398 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause389 P h v0 v1 hp v2 v4 v5
  · exact clause397 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause399 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause395 P h v1 hp v3 v5
  · exact clause398 P h v0 v1 v2 hp v3 v4 v5

private theorem clause400 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause388 P h v1 hp v2 v4
  · exact clause399 P h v0 v1 hp v2 v3 v4

private theorem clause401 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause400 P h hp v0 v1 v2 v3
  · exact clause376 P h hp v0 v3

private theorem clause402 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause401 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause403 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause4 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause5 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause404 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause403 P h v0 v1 v2 v3 hp v4
  · exact clause402 P h v1 hp v4

private theorem clause405 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause404 P h hp v0 v1 v2 v3
  · exact clause376 P h hp v0 v3

private theorem clause406 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause110 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause111 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause407 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause406 P h hp v2 v3 v4 v6 v7
  · exact clause59 P h v0 v1 hp v2 v5 v6

private theorem clause408 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause407 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause405 P h v1 v3 hp v6

private theorem clause409 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause408 P h v0 v1 v2 v3 hp v4 v5
  · exact clause402 P h v1 hp v5

private theorem clause410 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause409 P h hp v0 v1 v2 v3 v4
  · exact clause362 P h hp v0 v1 v4

private theorem clause411 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause410 P h v0 v1 v2 hp v3
  · exact clause323 P h hp v3

private theorem clause412 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause8 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause9 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause413 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause412 P h v0 v1 v4 hp v5 v6
  · exact clause332 P h v2 v3 v4 hp v6

private theorem clause414 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause413 P h v0 v1 hp v2 v3 v4 v6
  · exact clause59 P h v0 v1 hp v2 v4 v5

private theorem clause415 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause411 P h v1 v2 hp v5
  · exact clause414 P h v0 v1 v2 hp v3 v4 v5

private theorem clause416 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause415 P h v0 v1 v2 hp v3 v4
  · exact clause402 P h v1 hp v4

private theorem clause417 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause416 P h hp v0 v1 v2 v3
  · exact clause362 P h hp v0 v1 v3

private theorem clause418 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause417 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause419 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause8 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause9 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause420 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause419 P h v0 v1 v2 v3 hp v4
  · exact clause395 P h v1 v3 hp v4

private theorem clause421 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause420 P h hp v0 v1 v2 v3
  · exact clause376 P h hp v0 v3

private theorem clause422 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause122 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause123 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause423 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause49 P h v0 v1 hp v2 v5 v6
  · exact clause422 P h hp v2 v3 v4 v6 v7

private theorem clause424 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause423 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause421 P h v1 hp v3 v6

private theorem clause425 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause424 P h v0 v1 hp v2 v3 v4 v5
  · exact clause418 P h v1 hp v5

private theorem clause426 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause425 P h v0 v1 v2 hp v3 v4
  · exact clause395 P h v1 v2 hp v4

private theorem clause427 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause426 P h hp v0 v1 v2 v3
  · exact clause376 P h hp v0 v3

private theorem clause428 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause427 P h v0 v1 hp v2
  · exact clause288 P h v1 hp v2

private theorem clause429 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause405 P h v0 hp v3 v4
  · exact clause326 P h v1 v2 hp v3 v4

private theorem clause430 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause49 P h v0 v1 hp v2 v4 v5
  · exact clause429 P h v1 hp v2 v3 v6

private theorem clause431 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause428 P h v1 hp v5
  · exact clause430 P h v0 v1 v2 hp v3 v4 v5

private theorem clause432 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause431 P h v0 v1 hp v2 v3 v4
  · exact clause418 P h v1 hp v4

private theorem clause433 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause432 P h v0 v1 hp v2 v3
  · exact clause402 P h v1 hp v3

private theorem clause434 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 1 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause433 P h hp v0 v1 v2
  · exact clause376 P h hp v0 v2

private theorem clause435 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause434 P h v0 hp v1
  · exact clause323 P h hp v1

private theorem clause436 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause22 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause23 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause437 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause436 P h hp v0 v3 v4 v5 v7
  · exact clause85 P h hp v0 v1 v2 v5 v6

private theorem clause438 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause437 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause326 P h hp v1 v2 v3 v6

private theorem clause439 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v5
  · exact clause438 P h hp v0 v1 v2 v3 v4 v5

private theorem clause440 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause439 P h v0 v1 v2 v3 hp v4
  · exact clause323 P h hp v4

private theorem clause441 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause60 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause61 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause442 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause441 P h hp v0 v1 v2 v5 v6
  · exact clause46 P h hp v0 v3 v4 v5 v7

private theorem clause443 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause440 P h v2 v3 v4 hp v6
  · exact clause442 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause444 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause443 P h v0 hp v1 v2 v3 v4 v5
  · exact clause326 P h hp v1 v2 v3 v5

private theorem clause445 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v4
  · exact clause444 P h hp v0 v1 v2 v3 v4

private theorem clause446 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause445 P h v0 v1 v2 hp v3
  · exact clause323 P h hp v3

private theorem clause447 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause68 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause69 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause448 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause332 P h hp v2 v3 v4 v7
  · exact clause447 P h v0 v1 hp v2 v5 v6

private theorem clause449 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause448 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause46 P h hp v0 v2 v3 v4 v6

private theorem clause450 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause446 P h hp v1 v2 v5
  · exact clause449 P h v0 hp v1 v2 v3 v4 v5

private theorem clause451 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause402 P h hp v2 v4
  · exact clause450 P h hp v0 v1 v2 v3 v4

private theorem clause452 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause451 P h v0 v1 v2 hp v3
  · exact clause207 P h v2 hp v3

private theorem clause453 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause22 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause23 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause454 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause453 P h hp v0 v3 v4 v5 v7
  · exact clause95 P h hp v0 v1 v2 v5 v6

private theorem clause455 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause332 P h hp v1 v2 v3 v6
  · exact clause454 P h v0 hp v1 v2 v3 v4 v5 v6

private theorem clause456 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause455 P h v0 v1 v2 v3 hp v4 v5
  · exact clause452 P h v2 v3 hp v5

private theorem clause457 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause446 P h hp v1 v2 v4
  · exact clause456 P h v0 hp v1 v2 v3 v4

private theorem clause458 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v3
  · exact clause457 P h hp v0 v1 v2 v3

private theorem clause459 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause458 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause460 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause136 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause137 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause461 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause460 P h v0 v1 hp v2 v3 v4
  · exact clause459 P h hp v2 v4

private theorem clause462 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause461 P h v0 v1 v2 hp v3
  · exact clause323 P h hp v3

private theorem clause463 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause67 P h v0 v1 v2 v3 hp v6
  · exact clause16 P h v0 v1 v4 v5 hp v7

private theorem clause464 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause463 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause462 P h v2 hp v4 v6

private theorem clause465 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause464 P h v0 v1 v2 hp v3 v4 v5
  · exact clause459 P h hp v3 v5

private theorem clause466 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v4
  · exact clause465 P h v0 hp v1 v2 v3 v4

private theorem clause467 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause466 P h v0 v1 v2 hp v3
  · exact clause304 P h v0 hp v3

private theorem clause468 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause90 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause91 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause469 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause40 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause41 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause470 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause469 P h v0 v1 v4 v5 hp v7
  · exact clause468 P h v0 v1 v2 v3 hp v6

private theorem clause471 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause467 P h hp v1 v4 v6
  · exact clause470 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause472 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause471 P h v0 v1 hp v2 v3 v4 v5
  · exact clause462 P h v1 hp v3 v5

private theorem clause473 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause472 P h v0 v1 hp v2 v3 v4
  · exact clause459 P h hp v2 v4

private theorem clause474 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v3
  · exact clause473 P h hp v0 v1 v2 v3

private theorem clause475 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause474 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause476 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause100 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause101 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause477 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause476 P h hp v0 v1 v2 v3 v4
  · exact clause475 P h hp v2 v4

private theorem clause478 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause477 P h v0 hp v1 v2 v3
  · exact clause459 P h hp v1 v3

private theorem clause479 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause478 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause480 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause40 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause41 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause481 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause65 P h hp v0 v1 v2 v5 v6
  · exact clause480 P h hp v0 v3 v4 v5 v7

private theorem clause482 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause479 P h hp v3 v6
  · exact clause481 P h v0 v1 hp v2 v3 v4 v5 v6

private theorem clause483 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause482 P h v0 hp v1 v2 v3 v4 v5
  · exact clause475 P h hp v2 v5

private theorem clause484 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause483 P h v0 hp v1 v2 v3 v4
  · exact clause459 P h hp v1 v4

private theorem clause485 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v3
  · exact clause484 P h hp v0 v1 v2 v3

private theorem clause486 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause485 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause487 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause86 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause87 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause488 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause16 P h hp v0 v3 v4 v5 v7
  · exact clause487 P h hp v0 v1 v2 v5 v6

private theorem clause489 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause486 P h v4 hp v6
  · exact clause488 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause490 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause479 P h hp v3 v5
  · exact clause489 P h v0 v1 hp v2 v3 v4 v5

private theorem clause491 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause490 P h v0 hp v1 v2 v3 v4
  · exact clause475 P h hp v2 v4

private theorem clause492 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause491 P h v0 hp v1 v2 v3
  · exact clause459 P h hp v1 v3

private theorem clause493 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = true) (v1 : P.sgn 1 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v2
  · exact clause492 P h hp v0 v1 v2

private theorem clause494 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = true) (v1 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause493 P h v0 hp v1
  · exact clause323 P h hp v1

private theorem clause495 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause110 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause111 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause496 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause495 P h v0 v1 v2 hp v3 v4
  · exact clause494 P h hp v4

private theorem clause497 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause496 P h v0 v1 v2 hp v3
  · exact clause259 P h v2 hp v3

private theorem clause498 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause86 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause87 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause499 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause18 P h hp v0 v3 v4 v5 v7
  · exact clause498 P h hp v0 v1 v2 v5 v6

private theorem clause500 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause497 P h v1 v2 hp v6
  · exact clause499 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause501 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause500 P h v0 v1 v2 hp v3 v4 v5
  · exact clause494 P h hp v5

private theorem clause502 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause402 P h hp v2 v4
  · exact clause501 P h hp v0 v1 v2 v3 v4

private theorem clause503 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause502 P h v0 v1 v2 hp v3
  · exact clause187 P h v0 v2 hp v3

private theorem clause504 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause44 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause45 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause505 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause65 P h hp v0 v1 v2 v5 v6
  · exact clause504 P h hp v0 v3 v4 v5 v7

private theorem clause506 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause505 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause503 P h v1 v2 hp v6

private theorem clause507 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause497 P h v1 v2 hp v5
  · exact clause506 P h v0 v1 v2 hp v3 v4 v5

private theorem clause508 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause507 P h v0 v1 v2 hp v3 v4
  · exact clause494 P h hp v4

private theorem clause509 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause418 P h hp v1 v3
  · exact clause508 P h hp v0 v1 v2 v3

private theorem clause510 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause509 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause511 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause104 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause105 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause512 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause511 P h v0 hp v1 v2 v3 v4
  · exact clause510 P h v0 hp v4

private theorem clause513 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause512 P h v0 v1 hp v2 v3
  · exact clause494 P h hp v3

private theorem clause514 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause513 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause515 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause14 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause15 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause516 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause515 P h hp v0 v3 v4 v5 v7
  · exact clause85 P h hp v0 v1 v2 v5 v6

private theorem clause517 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause516 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause514 P h v1 hp v6

private theorem clause518 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause517 P h v0 v1 hp v2 v3 v4 v5
  · exact clause510 P h v1 hp v5

private theorem clause519 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause518 P h v0 v1 hp v2 v3 v4
  · exact clause494 P h hp v4

private theorem clause520 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v3
  · exact clause519 P h hp v0 v1 v2 v3

private theorem clause521 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause520 P h v0 v1 hp v2
  · exact clause323 P h hp v2

private theorem clause522 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause60 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause61 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause523 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause522 P h hp v0 v1 v2 v5 v6
  · exact clause36 P h hp v0 v3 v4 v5 v7

private theorem clause524 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause521 P h v1 hp v6
  · exact clause523 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause525 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause524 P h v0 v1 v2 hp v3 v4 v5
  · exact clause514 P h v1 hp v5

private theorem clause526 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause525 P h v0 v1 hp v2 v3 v4
  · exact clause510 P h v1 hp v4

private theorem clause527 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause526 P h v0 v1 hp v2 v3
  · exact clause494 P h hp v3

private theorem clause528 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.sgn 1 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v2
  · exact clause527 P h hp v0 v1 v2

private theorem clause529 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause528 P h v0 hp v1
  · exact clause323 P h hp v1

private theorem clause530 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause122 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause123 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause531 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause529 P h hp v4
  · exact clause530 P h hp v0 v1 v2 v3 v4

private theorem clause532 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause531 P h v0 v1 hp v2 v3
  · exact clause494 P h hp v3

private theorem clause533 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause532 P h v0 v1 hp v2
  · exact clause259 P h v1 hp v2

private theorem clause534 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause67 P h v0 v1 v2 v3 hp v6
  · exact clause18 P h v0 v1 v4 v5 hp v7

private theorem clause535 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause533 P h v3 hp v6
  · exact clause534 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause536 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause529 P h hp v5
  · exact clause535 P h v0 v1 hp v2 v3 v4 v5

private theorem clause537 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause536 P h v0 v1 v2 hp v3 v4
  · exact clause494 P h hp v4

private theorem clause538 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v3
  · exact clause537 P h v0 hp v1 v2 v3

private theorem clause539 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause538 P h v0 v1 hp v2
  · exact clause304 P h v0 hp v2

private theorem clause540 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause44 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause45 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause541 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause540 P h v0 v1 v4 v5 hp v7
  · exact clause468 P h v0 v1 v2 v3 hp v6

private theorem clause542 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause539 P h hp v2 v6
  · exact clause541 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause543 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause533 P h v2 hp v5
  · exact clause542 P h v0 v1 v2 hp v3 v4 v5

private theorem clause544 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause529 P h hp v4
  · exact clause543 P h v0 hp v1 v2 v3 v4

private theorem clause545 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause544 P h v0 v1 hp v2 v3
  · exact clause494 P h hp v3

private theorem clause546 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.sgn 1 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v2
  · exact clause545 P h hp v0 v1 v2

private theorem clause547 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause546 P h v0 hp v1
  · exact clause323 P h hp v1

private theorem clause548 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause140 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause141 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause549 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause547 P h hp v4
  · exact clause548 P h v0 hp v1 v2 v3 v4

private theorem clause550 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause529 P h hp v3
  · exact clause549 P h hp v0 v1 v2 v3

private theorem clause551 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.sgn 1 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause550 P h v0 hp v1 v2
  · exact clause494 P h hp v2

private theorem clause552 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = true) (v1 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause551 P h v0 hp v1
  · exact clause323 P h hp v1

private theorem clause553 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause14 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause15 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause554 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause553 P h hp v0 v3 v4 v5 v7
  · exact clause95 P h hp v0 v1 v2 v5 v6

private theorem clause555 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause554 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause552 P h hp v6

private theorem clause556 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause547 P h hp v5
  · exact clause555 P h v0 v1 hp v2 v3 v4 v5

private theorem clause557 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause529 P h hp v4
  · exact clause556 P h v0 hp v1 v2 v3 v4

private theorem clause558 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause557 P h v0 hp v1 v2 v3
  · exact clause494 P h hp v3

private theorem clause559 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.sgn 1 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v2
  · exact clause558 P h hp v0 v1 v2

private theorem clause560 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause559 P h v0 hp v1
  · exact clause323 P h hp v1

private theorem clause561 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause68 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause69 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause562 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause561 P h hp v0 v1 v2 v5 v6
  · exact clause36 P h hp v0 v3 v4 v5 v7

private theorem clause563 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause560 P h hp v6
  · exact clause562 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause564 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause563 P h v0 v1 v2 hp v3 v4 v5
  · exact clause552 P h hp v5

private theorem clause565 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause547 P h hp v4
  · exact clause564 P h v0 v1 hp v2 v3 v4

private theorem clause566 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause529 P h hp v3
  · exact clause565 P h v0 hp v1 v2 v3

private theorem clause567 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.sgn 1 10 = 1) (v2 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause566 P h v0 hp v1 v2
  · exact clause494 P h hp v2

private theorem clause568 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.sgn 1 10 = 1) (v1 : P.sgn 2 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause435 P h hp v1
  · exact clause567 P h hp v0 v1

private theorem clause569 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.sgn 2 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause568 P h hp v0
  · exact clause323 P h hp v0

private theorem clause570 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause68 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause69 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause571 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause19 P h v0 v1 v4 v5 hp v7
  · exact clause570 P h v0 v1 v2 v3 hp v6

private theorem clause572 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause133 P h v2 v3 hp v4 v5 v6
  · exact clause571 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause573 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause572 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause569 P h hp

private theorem clause574 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause42 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause43 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause575 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause95 P h v0 v1 v2 v3 hp v6
  · exact clause574 P h v0 v1 v4 v5 hp v7

private theorem clause576 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause133 P h v2 v3 hp v4 v5 v6
  · exact clause575 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause577 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause573 P h hp v0 v1 v2 v3 v4
  · exact clause576 P h hp v0 v1 v2 v3 v4 v5

private theorem clause578 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause577 P h v0 v1 v2 v3 v4 hp
  · exact clause569 P h hp

private theorem clause579 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause6 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause7 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause580 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause579 P h hp v0 v3 v4 v5 v7
  · exact clause351 P h hp v0 v1 v2 v5 v6

private theorem clause581 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause133 P h v1 v2 hp v3 v5 v6
  · exact clause580 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause582 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause581 P h hp v0 v1 v2 v3 v4 v5
  · exact clause578 P h hp v0 v1 v2 v4

private theorem clause583 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause582 P h v0 v1 v2 v3 v4 hp
  · exact clause569 P h hp

private theorem clause584 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause59 P h hp v0 v1 v2 v5 v6
  · exact clause31 P h hp v0 v3 v4 v5 v7

private theorem clause585 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause133 P h v1 v2 hp v3 v5 v6
  · exact clause584 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause586 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause585 P h v0 v1 v2 v3 hp v4 v5
  · exact clause583 P h v1 v2 v3 hp v4

private theorem clause587 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause586 P h hp v0 v1 v2 v3 v4
  · exact clause578 P h hp v0 v1 v2 v3

private theorem clause588 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause587 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause589 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause2 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause3 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause590 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause589 P h v0 v1 hp v4 v5 v7
  · exact clause143 P h v2 v3 hp v4 v6 v7

private theorem clause591 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause588 P h v2 v3 hp v5
  · exact clause590 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause592 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause59 P h v0 v1 v2 v3 hp v4
  · exact clause591 P h v0 v1 v2 v3 hp v4 v5

private theorem clause593 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause592 P h v0 v1 v2 v3 v4 hp
  · exact clause569 P h hp

private theorem clause594 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause29 P h v0 v1 v4 v5 hp v7
  · exact clause351 P h v0 v1 v2 v3 hp v6

private theorem clause595 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause594 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause143 P h v2 v3 hp v4 v5 v6

private theorem clause596 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause593 P h hp v0 v1 v2 v4
  · exact clause595 P h hp v0 v1 v2 v3 v4 v5

private theorem clause597 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause588 P h v1 v2 hp v3
  · exact clause596 P h v0 v1 v2 hp v3 v4

private theorem clause598 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause597 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause599 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause17 P h hp v0 v3 v4 v5 v7
  · exact clause95 P h hp v0 v1 v2 v5 v6

private theorem clause600 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause599 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause143 P h v1 v2 hp v3 v5 v6

private theorem clause601 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause598 P h hp v0 v1 v4
  · exact clause600 P h hp v0 v1 v2 v3 v4 v5

private theorem clause602 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause588 P h v0 v1 hp v3
  · exact clause601 P h v0 v1 hp v2 v3 v4

private theorem clause603 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause602 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause604 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause38 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause39 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause605 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause604 P h v0 v1 v2 v3 v4 hp
  · exact clause569 P h hp

private theorem clause606 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause68 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause69 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause607 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause606 P h hp v0 v1 v2 v5 v6
  · exact clause605 P h hp v0 v3 v4 v5

private theorem clause608 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause607 P h v0 v1 v2 hp v3 v4 v5
  · exact clause143 P h v1 v2 hp v3 v5 v6

private theorem clause609 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause603 P h v1 v2 hp v4
  · exact clause608 P h v0 v1 v2 v3 hp v4 v5

private theorem clause610 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause598 P h hp v0 v1 v3
  · exact clause609 P h hp v0 v1 v2 v3 v4

private theorem clause611 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = 1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause588 P h v0 v1 hp v2
  · exact clause610 P h v0 v1 hp v2 v3

private theorem clause612 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause611 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause613 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause134 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause135 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause614 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v0 v1 hp
  · exact clause613 P h v0 v1 v2 v3 hp v4

private theorem clause615 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause614 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause616 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause20 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause21 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause617 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause616 P h v0 v1 v2 v3 v4 hp
  · exact clause569 P h hp

private theorem clause618 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause70 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause71 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause619 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause618 P h v0 v1 v2 v3 hp v6
  · exact clause617 P h v0 v1 v4 v5 hp

private theorem clause620 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause615 P h v2 v3 hp v4
  · exact clause619 P h v0 v1 v2 v3 hp v4 v5

private theorem clause621 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v2 v3 hp
  · exact clause620 P h v0 v1 v2 v3 v4 hp

private theorem clause622 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause11 P h v0 v1 v4 v5 hp v7
  · exact clause58 P h v0 v1 v2 v3 hp v6

private theorem clause623 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause622 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause621 P h v0 hp v1 v2 v4

private theorem clause624 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause615 P h v1 v2 hp v3
  · exact clause623 P h v0 v1 v2 hp v3 v4 v5

private theorem clause625 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v1 v2 hp
  · exact clause624 P h v0 v1 v2 v3 hp v4

private theorem clause626 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause625 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause627 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause138 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause139 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause628 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v0 v1 hp
  · exact clause627 P h v0 v1 v2 v3 hp v4

private theorem clause629 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause628 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause630 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause12 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause13 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause631 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause630 P h v0 v1 hp v4 v5 v6
  · exact clause629 P h v2 v3 hp v4

private theorem clause632 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause58 P h v0 hp v1 v2 v4 v5
  · exact clause631 P h v0 hp v1 v2 v3 v4 v6

private theorem clause633 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause632 P h v0 v1 v2 hp v3 v4 v5
  · exact clause626 P h v0 v1 v2 hp

private theorem clause634 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v1 v2 hp
  · exact clause633 P h v0 v1 v2 v3 hp v4

private theorem clause635 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause634 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause636 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause70 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause71 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause637 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause1 P h v0 hp v3 v4 v5 v7
  · exact clause636 P h v0 hp v1 v2 v5 v6

private theorem clause638 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause637 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause629 P h v1 v2 hp v3

private theorem clause639 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause638 P h v0 v1 v2 v3 hp v4 v5
  · exact clause635 P h v0 v1 v2 hp

private theorem clause640 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause639 P h v0 v1 v2 hp v3 v4
  · exact clause626 P h v0 v1 v2 hp

private theorem clause641 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v1 v2 hp
  · exact clause640 P h v0 v1 v2 hp v3

private theorem clause642 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause641 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause643 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause82 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause83 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause644 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause643 P h v0 hp v1 v2 v5 v6
  · exact clause37 P h v0 hp v3 v4 v5 v7

private theorem clause645 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause644 P h v0 v1 v2 hp v3 v4 v5 v6
  · exact clause629 P h v1 v2 hp v3

private theorem clause646 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause642 P h hp v0 v1
  · exact clause645 P h hp v0 v1 v2 v3 v4 v5

private theorem clause647 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v0 v1 hp
  · exact clause646 P h v0 v1 v2 v3 hp v4

private theorem clause648 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause647 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause649 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause24 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause25 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause650 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause649 P h v0 hp v3 v4 v5 v7
  · exact clause94 P h v0 hp v1 v2 v5 v6

private theorem clause651 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause648 P h v1 v2 v4 hp
  · exact clause650 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause652 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause651 P h v0 v1 v2 hp v3 v4 v5
  · exact clause629 P h v1 v2 hp v3

private theorem clause653 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause642 P h hp v0 v1
  · exact clause652 P h hp v0 v1 v2 v3 v4

private theorem clause654 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v0 v1 hp
  · exact clause653 P h v0 v1 v2 hp v3

private theorem clause655 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause654 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause656 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause32 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause33 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause657 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause615 P h v2 v3 hp v4
  · exact clause656 P h v0 v1 hp v4 v5 v6

private theorem clause658 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause657 P h v0 hp v1 v2 v3 v4 v6
  · exact clause94 P h v0 hp v1 v2 v4 v5

private theorem clause659 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause655 P h v1 v2 hp
  · exact clause658 P h v0 v1 v2 hp v3 v4 v5

private theorem clause660 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause642 P h hp v0 v1
  · exact clause659 P h hp v0 v1 v2 v3 v4

private theorem clause661 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v0 v1 hp
  · exact clause660 P h v0 v1 v2 hp v3

private theorem clause662 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause661 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause663 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause82 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause83 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause664 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause663 P h v0 hp v1 v2 v5 v6
  · exact clause47 P h v0 hp v3 v4 v5 v7

private theorem clause665 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause615 P h v1 v2 hp v3
  · exact clause664 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause666 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause665 P h v0 v1 v2 v3 hp v4 v5
  · exact clause662 P h v1 v2 hp

private theorem clause667 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause655 P h v1 v2 hp
  · exact clause666 P h v0 v1 v2 hp v3 v4

private theorem clause668 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause642 P h hp v0 v1
  · exact clause667 P h hp v0 v1 v2 v3

private theorem clause669 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause612 P h v0 v1 hp
  · exact clause668 P h v0 v1 hp v2

private theorem clause670 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause669 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause671 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause128 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause129 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause672 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause671 P h v0 hp v1 v2 v3 v4
  · exact clause670 P h v0 hp

private theorem clause673 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause672 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause674 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause79 P h v0 hp v1 v2 v5 v6
  · exact clause47 P h v0 hp v3 v4 v5 v7

private theorem clause675 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause674 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause673 P h v1 v3 v4 hp

private theorem clause676 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause675 P h v0 v1 hp v2 v3 v4 v5
  · exact clause670 P h v1 hp

private theorem clause677 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause676 P h v0 v1 v2 v3 v4 hp
  · exact clause569 P h hp

private theorem clause678 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause11 P h v0 hp v3 v4 v5 v7
  · exact clause67 P h v0 hp v1 v2 v5 v6

private theorem clause679 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause678 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause677 P h hp v0 v2 v3 v4

private theorem clause680 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause679 P h v0 v1 v2 v3 v4 hp v5
  · exact clause673 P h v0 v2 v3 hp

private theorem clause681 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause680 P h v0 hp v1 v2 v3 v4
  · exact clause670 P h v0 hp

private theorem clause682 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause681 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause683 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause377 P h v0 hp v1 v2 v5 v6
  · exact clause617 P h v0 hp v3 v4 v5

private theorem clause684 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause682 P h v1 v3 v4 hp
  · exact clause683 P h v0 v1 v2 v3 v4 hp v5

private theorem clause685 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause684 P h v0 v1 v2 v3 v4 hp
  · exact clause673 P h v1 v3 v4 hp

private theorem clause686 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) : False := by
  cases hp : P.lt 1 9 10
  · exact clause685 P h v0 v1 hp v2 v3
  · exact clause670 P h v1 hp

private theorem clause687 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause32 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause33 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause688 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause687 P h v0 hp v3 v4 v5 v7
  · exact clause468 P h v0 hp v1 v2 v5 v6

private theorem clause689 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause686 P h hp v0 v2 v3
  · exact clause688 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause690 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause682 P h v0 v2 v3 hp
  · exact clause689 P h v0 v1 v2 v3 hp v4 v5

private theorem clause691 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause690 P h v0 v1 v2 v3 hp v4
  · exact clause673 P h v0 v2 v3 hp

private theorem clause692 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause691 P h v0 hp v1 v2 v3
  · exact clause670 P h v0 hp

private theorem clause693 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause692 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause694 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause78 P h v0 hp v1 v2 v5 v6
  · exact clause605 P h v0 hp v3 v4 v5

private theorem clause695 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause125 P h v1 v2 v3 v4 hp v6
  · exact clause694 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause696 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause695 P h v0 v1 v2 hp v3 v4 v5
  · exact clause693 P h v1 hp v3

private theorem clause697 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause696 P h v0 v1 hp v2 v3 v4
  · exact clause670 P h v1 hp

private theorem clause698 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause697 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause699 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause2 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause3 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause700 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause699 P h v0 hp v3 v4 v5 v7
  · exact clause66 P h v0 hp v1 v2 v5 v6

private theorem clause701 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause125 P h v1 v2 v3 v4 hp v6
  · exact clause700 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause702 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause701 P h hp v0 v1 v2 v3 v4 v5
  · exact clause698 P h hp v0 v3 v4

private theorem clause703 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause702 P h v0 v1 hp v2 v3 v4
  · exact clause693 P h v0 hp v2

private theorem clause704 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause703 P h v0 hp v1 v2 v3
  · exact clause670 P h v0 hp

private theorem clause705 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause704 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause706 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause56 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause57 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause707 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause706 P h hp v0 v1 v2 v5 v6
  · exact clause29 P h hp v0 v3 v4 v5 v7

private theorem clause708 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause125 P h v1 v2 v3 v4 hp v6
  · exact clause707 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause709 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause708 P h v0 v1 v2 v3 v4 hp v5
  · exact clause705 P h v1 v4 hp

private theorem clause710 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause709 P h v0 v1 v2 hp v3 v4
  · exact clause693 P h v1 hp v3

private theorem clause711 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause710 P h v0 v1 hp v2 v3
  · exact clause670 P h v1 hp

private theorem clause712 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause711 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause713 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause92 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause93 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause714 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause17 P h hp v0 v3 v4 v5 v7
  · exact clause713 P h hp v0 v1 v2 v5 v6

private theorem clause715 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause125 P h v1 v2 v3 v4 hp v6
  · exact clause714 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause716 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause712 P h hp v0 v3
  · exact clause715 P h hp v0 v1 v2 v3 v4 v5

private theorem clause717 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause716 P h v0 v1 v2 v3 hp v4
  · exact clause705 P h v0 v3 hp

private theorem clause718 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause717 P h v0 v1 hp v2 v3
  · exact clause693 P h v0 hp v2

private theorem clause719 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause718 P h v0 hp v1 v2
  · exact clause670 P h v0 hp

private theorem clause720 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause719 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause721 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause120 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause121 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause722 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause721 P h v0 v1 v2 hp v3 v4
  · exact clause720 P h v0 hp

private theorem clause723 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause722 P h v0 hp v1 v2 v3
  · exact clause670 P h v0 hp

private theorem clause724 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause723 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause725 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause67 P h hp v0 v1 v2 v5 v6
  · exact clause37 P h hp v0 v3 v4 v5 v7

private theorem clause726 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause725 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause724 P h v1 v3 hp

private theorem clause727 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause726 P h v0 v1 v2 v3 hp v4 v5
  · exact clause720 P h v1 hp

private theorem clause728 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause727 P h v0 v1 hp v2 v3 v4
  · exact clause670 P h v1 hp

private theorem clause729 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause728 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause730 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause12 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause13 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause731 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause730 P h hp v0 v3 v4 v5 v7
  · exact clause468 P h hp v0 v1 v2 v5 v6

private theorem clause732 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause729 P h v0 v1 v3 hp
  · exact clause731 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause733 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause732 P h v0 v1 v2 v3 v4 hp v5
  · exact clause724 P h v1 v3 hp

private theorem clause734 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause733 P h v0 v1 v2 v3 hp v4
  · exact clause720 P h v1 hp

private theorem clause735 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause734 P h v0 v1 hp v2 v3
  · exact clause670 P h v1 hp

private theorem clause736 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 2 8 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause735 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause737 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause42 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause43 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause738 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause66 P h hp v0 v1 v2 v5 v6
  · exact clause737 P h hp v0 v3 v4 v5 v7

private theorem clause739 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause127 P h v1 v2 v3 v4 hp v6
  · exact clause738 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause740 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause736 P h v0 v1 hp
  · exact clause739 P h v0 v1 v2 hp v3 v4 v5

private theorem clause741 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause740 P h v0 v1 v2 hp v3 v4
  · exact clause720 P h v1 hp

private theorem clause742 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause741 P h v0 v1 hp v2 v3
  · exact clause670 P h v1 hp

private theorem clause743 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause742 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause744 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause92 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause93 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause745 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause19 P h hp v0 v3 v4 v5 v7
  · exact clause744 P h hp v0 v1 v2 v5 v6

private theorem clause746 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause127 P h v1 v2 v3 v4 hp v6
  · exact clause745 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause747 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause746 P h v0 v1 v2 v3 v4 hp v5
  · exact clause743 P h v0 v1 hp

private theorem clause748 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause736 P h v0 v1 hp
  · exact clause747 P h v0 v1 v2 hp v3 v4

private theorem clause749 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause748 P h v0 v1 v2 hp v3
  · exact clause720 P h v1 hp

private theorem clause750 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause749 P h v0 v1 hp v2
  · exact clause670 P h v1 hp

private theorem clause751 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause750 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause752 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = true) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause56 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause57 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause753 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause752 P h hp v0 v1 v2 v5 v6
  · exact clause31 P h hp v0 v3 v4 v5 v7

private theorem clause754 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause127 P h v1 v2 v3 v4 hp v6
  · exact clause753 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause755 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause754 P h hp v0 v1 v2 v3 v4 v5
  · exact clause751 P h hp v0

private theorem clause756 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause755 P h v0 v1 v2 hp v3 v4
  · exact clause720 P h v0 hp

private theorem clause757 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause756 P h v0 hp v1 v2 v3
  · exact clause670 P h v0 hp

private theorem clause758 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause757 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause759 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause6 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause7 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause760 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause759 P h hp v0 v3 v4 v5 v7
  · exact clause78 P h hp v0 v1 v2 v5 v6

private theorem clause761 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause127 P h v1 v2 v3 v4 hp v6
  · exact clause760 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause762 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause758 P h v1 v3 hp
  · exact clause761 P h v0 v1 v2 v3 v4 hp v5

private theorem clause763 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause762 P h hp v0 v1 v2 v3 v4
  · exact clause751 P h hp v0

private theorem clause764 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause763 P h v0 v1 v2 hp v3
  · exact clause720 P h v0 hp

private theorem clause765 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause764 P h v0 hp v1 v2
  · exact clause670 P h v0 hp

private theorem clause766 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 2 8 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause765 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause767 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause24 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause25 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause768 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause377 P h hp v0 v1 v2 v5 v6
  · exact clause767 P h hp v0 v3 v4 v5 v7

private theorem clause769 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause768 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause724 P h v1 v3 hp

private theorem clause770 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause769 P h v0 v1 v2 hp v3 v4 v5
  · exact clause766 P h v1 hp

private theorem clause771 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause770 P h hp v0 v1 v2 v3 v4
  · exact clause751 P h hp v0

private theorem clause772 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause771 P h v0 v1 hp v2 v3
  · exact clause720 P h v0 hp

private theorem clause773 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause772 P h v0 hp v1 v2
  · exact clause670 P h v0 hp

private theorem clause774 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause773 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause775 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause1 P h hp v0 v3 v4 v5 v7
  · exact clause79 P h hp v0 v1 v2 v5 v6

private theorem clause776 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause775 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause724 P h v1 v3 hp

private theorem clause777 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause776 P h v0 v1 v2 v3 v4 hp v5
  · exact clause774 P h v1 hp

private theorem clause778 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = true) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause777 P h v0 v1 v2 hp v3 v4
  · exact clause766 P h v1 hp

private theorem clause779 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause778 P h hp v0 v1 v2 v3
  · exact clause751 P h hp v0

private theorem clause780 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.lt 1 9 10 = false) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause779 P h v0 v1 hp v2
  · exact clause720 P h v0 hp

private theorem clause781 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) (v1 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause780 P h v0 hp v1
  · exact clause670 P h v0 hp

private theorem clause782 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause781 P h v0 hp
  · exact clause569 P h hp

private theorem clause783 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause74 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause75 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause784 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause97 P h v2 v3 v4 v5 hp v7
  · exact clause783 P h v0 v1 v2 v3 v6 hp

private theorem clause785 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause1 P h hp v0 v3 v4 v5 v6
  · exact clause784 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause786 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause785 P h v0 hp v1 v2 v3 v4 v5
  · exact clause782 P h hp

private theorem clause787 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause786 P h v0 v1 v2 v3 v4 hp
  · exact clause569 P h hp

private theorem clause788 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause24 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause25 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause789 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause48 P h hp v0 v1 v2 v5 v6
  · exact clause788 P h hp v0 v3 v4 v5 v7

private theorem clause790 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause97 P h v1 v2 v3 v4 hp v6
  · exact clause789 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause791 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause787 P h v0 v2 v3 v4 hp
  · exact clause790 P h v0 v1 v2 v3 v4 hp v5

private theorem clause792 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause791 P h v0 hp v1 v2 v3 v4
  · exact clause782 P h hp

private theorem clause793 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause792 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause794 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause12 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause13 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause795 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause794 P h hp v0 v3 v4 v5 v7
  · exact clause84 P h hp v0 v1 v2 v5 v6

private theorem clause796 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause97 P h v1 v2 v3 v4 hp v6
  · exact clause795 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause797 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause793 P h hp v1 v2 v3
  · exact clause796 P h hp v0 v1 v2 v3 v4 v5

private theorem clause798 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause797 P h hp v0 v1 v2 v3 v4
  · exact clause782 P h hp

private theorem clause799 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause798 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause800 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause62 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause63 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause801 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause800 P h hp v0 v1 v2 v5 v6
  · exact clause37 P h hp v0 v3 v4 v5 v7

private theorem clause802 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause97 P h v1 v2 v3 v4 hp v6
  · exact clause801 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause803 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause802 P h v0 v1 v2 v3 v4 hp v5
  · exact clause799 P h v2 v3 v4 hp

private theorem clause804 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause793 P h hp v1 v2 v3
  · exact clause803 P h hp v0 v1 v2 v3 v4

private theorem clause805 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause804 P h hp v0 v1 v2 v3
  · exact clause782 P h hp

private theorem clause806 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause805 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause807 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause108 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause109 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause808 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause806 P h hp v1 v2
  · exact clause807 P h v0 hp v1 v2 v3 v4

private theorem clause809 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause808 P h hp v0 v1 v2 v3
  · exact clause782 P h hp

private theorem clause810 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause809 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause811 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause65 P h hp v0 v1 v2 v5 v6
  · exact clause37 P h hp v0 v3 v4 v5 v7

private theorem clause812 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause811 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause810 P h v3 v4 hp

private theorem clause813 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause806 P h hp v2 v3
  · exact clause812 P h v0 v1 hp v2 v3 v4 v5

private theorem clause814 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause813 P h v0 hp v1 v2 v3 v4
  · exact clause782 P h hp

private theorem clause815 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause814 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause816 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause12 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause13 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause817 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause815 P h v1 v2 v3 hp
  · exact clause816 P h v0 v1 v2 v3 hp v4

private theorem clause818 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause817 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause819 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause86 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause87 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause820 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause818 P h hp v0 v3 v4
  · exact clause819 P h hp v0 v1 v2 v5 v6

private theorem clause821 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause815 P h v0 v3 v4 hp
  · exact clause820 P h v0 v1 v2 v3 v4 hp v5

private theorem clause822 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause821 P h v0 v1 v2 v3 v4 hp
  · exact clause810 P h v3 v4 hp

private theorem clause823 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) : False := by
  cases hp : P.lt 1 9 10
  · exact clause806 P h hp v2 v3
  · exact clause822 P h v0 v1 hp v2 v3

private theorem clause824 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) : False := by
  cases hp : P.lt 1 8 10
  · exact clause823 P h v0 hp v1 v2
  · exact clause782 P h hp

private theorem clause825 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause24 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause25 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause826 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause389 P h hp v0 v1 v2 v5 v6
  · exact clause825 P h hp v0 v3 v4 v5 v7

private theorem clause827 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause826 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause824 P h hp v2 v3

private theorem clause828 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause827 P h v0 v1 v2 v3 v4 hp v5
  · exact clause810 P h v2 v3 hp

private theorem clause829 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause806 P h hp v1 v2
  · exact clause828 P h v0 hp v1 v2 v3 v4

private theorem clause830 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause829 P h hp v0 v1 v2 v3
  · exact clause782 P h hp

private theorem clause831 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause830 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause832 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause1 P h hp v0 v3 v4 v5 v7
  · exact clause77 P h hp v0 v1 v2 v5 v6

private theorem clause833 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause832 P h v0 v1 v2 v3 v4 hp v5 v6
  · exact clause831 P h v3 v4 hp

private theorem clause834 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause833 P h hp v0 v1 v2 v3 v4 v5
  · exact clause824 P h hp v2 v3

private theorem clause835 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause834 P h v0 v1 v2 v3 hp v4
  · exact clause810 P h v2 v3 hp

private theorem clause836 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause806 P h hp v1 v2
  · exact clause835 P h v0 hp v1 v2 v3

private theorem clause837 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause836 P h hp v0 v1 v2
  · exact clause782 P h hp

private theorem clause838 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause837 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause839 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause52 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause53 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause840 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause115 P h v2 v3 v4 v5 hp v7
  · exact clause839 P h v0 v1 v2 v3 v6 hp

private theorem clause841 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause840 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause31 P h hp v0 v3 v4 v5 v6

private theorem clause842 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v3
  · exact clause841 P h v0 v1 v2 hp v3 v4 v5

private theorem clause843 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause842 P h v0 hp v1 v2 v3 v4
  · exact clause782 P h hp

private theorem clause844 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause843 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause845 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause102 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause103 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause846 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause49 P h v0 v1 v2 v3 v6 hp
  · exact clause845 P h v2 v3 v4 v5 hp v7

private theorem clause847 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause846 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause31 P h hp v0 v3 v4 v5 v6

private theorem clause848 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause847 P h v0 v1 hp v2 v3 v4 v5
  · exact clause844 P h v0 hp v3 v4

private theorem clause849 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v2
  · exact clause848 P h v0 v1 hp v2 v3 v4

private theorem clause850 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause849 P h v0 hp v1 v2 v3
  · exact clause782 P h hp

private theorem clause851 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause850 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause852 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause6 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause7 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause853 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause851 P h v1 v3 hp
  · exact clause852 P h v0 v1 v2 v3 hp v4

private theorem clause854 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v2
  · exact clause853 P h v0 v1 hp v2 v3

private theorem clause855 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause854 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause856 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause102 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause103 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause857 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause369 P h v0 v1 v2 v3 v6 hp
  · exact clause856 P h v2 v3 v4 v5 hp v7

private theorem clause858 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause855 P h hp v0 v4
  · exact clause857 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause859 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause851 P h v0 v4 hp
  · exact clause858 P h v0 v1 v2 v3 v4 hp v5

private theorem clause860 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v3
  · exact clause859 P h v0 v1 v2 hp v3 v4

private theorem clause861 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause860 P h v0 hp v1 v2 v3
  · exact clause782 P h hp

private theorem clause862 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause861 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause863 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause115 P h v2 v3 v4 v5 hp v7
  · exact clause76 P h v0 v1 v2 v3 v6 hp

private theorem clause864 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause862 P h v1 hp v4
  · exact clause863 P h v0 v1 v2 hp v3 v4 v5 v6

private theorem clause865 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause855 P h hp v0 v3
  · exact clause864 P h hp v0 v1 v2 v3 v4 v5

private theorem clause866 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause851 P h v0 v3 hp
  · exact clause865 P h v0 v1 v2 v3 hp v4

private theorem clause867 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v2
  · exact clause866 P h v0 v1 hp v2 v3

private theorem clause868 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause867 P h v0 hp v1 v2
  · exact clause782 P h hp

private theorem clause869 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause868 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause870 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause42 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause43 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause871 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause869 P h hp v2
  · exact clause870 P h v0 hp v1 v2 v3 v4

private theorem clause872 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v1
  · exact clause871 P h v0 hp v1 v2 v3

private theorem clause873 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause872 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause874 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause115 P h v2 v3 v4 v5 hp v7
  · exact clause64 P h v0 v1 v2 v3 v6 hp

private theorem clause875 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause874 P h hp v0 v1 v2 v3 v4 v5 v6
  · exact clause873 P h hp v4 v5

private theorem clause876 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause869 P h hp v3
  · exact clause875 P h hp v0 v1 v2 v3 v4 v5

private theorem clause877 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v2
  · exact clause876 P h v0 v1 hp v2 v3 v4

private theorem clause878 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause877 P h hp v0 v1 v2 v3
  · exact clause782 P h hp

private theorem clause879 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause878 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause880 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause102 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause103 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause881 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v2
  · exact clause880 P h v0 v1 hp v2 v3 v4

private theorem clause882 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause881 P h hp v0 v1 v2 v3
  · exact clause782 P h hp

private theorem clause883 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause882 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause884 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause60 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause61 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause885 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause884 P h v0 v1 v2 v3 v5 hp
  · exact clause883 P h v3 v4 hp

private theorem clause886 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = -1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause885 P h v0 v1 v2 hp v3 v4
  · exact clause879 P h hp v3 v4

private theorem clause887 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 0 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause886 P h hp v0 v1 v2 v3
  · exact clause873 P h hp v2 v3

private theorem clause888 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 0 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause869 P h hp v1
  · exact clause887 P h hp v0 v1 v2

private theorem clause889 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = false) (v1 : P.sgn 0 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause888 P h hp v0 v1
  · exact clause782 P h hp

private theorem clause890 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause19 P h hp v0 v3 v4 v5 v7
  · exact clause85 P h hp v0 v1 v2 v5 v6

private theorem clause891 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause890 P h v0 v1 v2 v3 v4 v5 hp v6
  · exact clause883 P h v2 v4 hp

private theorem clause892 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause891 P h v0 v1 v2 v3 v4 hp v5
  · exact clause889 P h v4 hp

private theorem clause893 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause869 P h hp v3
  · exact clause892 P h hp v0 v1 v2 v3 v4

private theorem clause894 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v2
  · exact clause893 P h v0 v1 hp v2 v3

private theorem clause895 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause894 P h hp v0 v1 v2
  · exact clause782 P h hp

private theorem clause896 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = false) (v1 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause895 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause897 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause88 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause89 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause898 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = false) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause115 P h v2 v3 v4 v5 hp v7
  · exact clause897 P h v0 v1 v2 v3 v6 hp

private theorem clause899 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = false) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause19 P h hp v0 v3 v4 v5 v6
  · exact clause898 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause900 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause896 P h hp v3
  · exact clause899 P h v0 v1 hp v2 v3 v4 v5

private theorem clause901 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = false) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause900 P h v0 v1 v2 v3 hp v4
  · exact clause889 P h v3 hp

private theorem clause902 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = true) (v2 : P.lt 2 9 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause869 P h hp v2
  · exact clause901 P h hp v0 v1 v2 v3

private theorem clause903 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 9 10 = false) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause838 P h hp v1
  · exact clause902 P h v0 hp v1 v2

private theorem clause904 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = false) (v1 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause903 P h hp v0 v1
  · exact clause782 P h hp

private theorem clause905 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause904 P h v0 hp
  · exact clause569 P h hp

private theorem clause906 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause88 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause89 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause907 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause906 P h v0 v1 hp v2 v3 v4
  · exact clause782 P h hp

private theorem clause908 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause116 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause117 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause909 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = true) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause908 P h v0 v1 v2 hp v3 v4

private theorem clause910 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause909 P h hp v0 v1 v2 v3
  · exact clause782 P h hp

private theorem clause911 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.lt 2 8 10 = true) (v2 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause910 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause912 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause17 P h hp v0 v2 v3 v4 v6
  · exact clause907 P h hp v0 v1 v4 v5

private theorem clause913 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause912 P h v0 v1 hp v2 v3 v4 v5
  · exact clause911 P h v1 hp v4

private theorem clause914 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause913 P h v0 v1 hp v2 v3 v4

private theorem clause915 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause914 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause916 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause64 P h hp v0 v1 v2 v5 v6
  · exact clause605 P h hp v0 v3 v4 v5

private theorem clause917 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause915 P h v0 v2 hp v5
  · exact clause916 P h v0 v1 v2 v3 v4 hp v5

private theorem clause918 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause917 P h v0 v1 v2 hp v3 v4
  · exact clause911 P h v2 hp v4

private theorem clause919 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause918 P h v0 v1 v2 hp v3

private theorem clause920 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause919 P h v0 hp v1 v2
  · exact clause782 P h hp

private theorem clause921 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause2 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause3 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause922 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause921 P h v0 v1 v2 hp v3 v4

private theorem clause923 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause922 P h v0 v1 v2 v3 hp
  · exact clause569 P h hp

private theorem clause924 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause52 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause53 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause925 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = false) (v5 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause924 P h v0 v1 v2 v3 hp v5
  · exact clause923 P h v0 v1 v4 hp

private theorem clause926 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause925 P h v0 hp v1 v2 v3 v4
  · exact clause920 P h hp v2 v4

private theorem clause927 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause926 P h v0 v1 v2 hp v3
  · exact clause911 P h v2 hp v3

private theorem clause928 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause927 P h v0 hp v1 v2
  · exact clause782 P h hp

private theorem clause929 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause29 P h v0 v1 v4 v5 hp v7
  · exact clause76 P h v0 v1 v2 v3 hp v6

private theorem clause930 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause928 P h hp v2 v5
  · exact clause929 P h hp v0 v1 v2 v3 v4 v5 v6

private theorem clause931 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause930 P h hp v0 v1 v2 v3 v4 v5
  · exact clause920 P h hp v1 v4

private theorem clause932 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause931 P h v0 v1 hp v2 v3 v4
  · exact clause911 P h v1 hp v3

private theorem clause933 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause932 P h v0 v1 hp v2 v3

private theorem clause934 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.sgn 1 10 = -1) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause933 P h hp v0 v1 v2
  · exact clause782 P h hp

private theorem clause935 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause934 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause936 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause32 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause33 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause937 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause113 P h v2 v3 hp v4 v6 v7
  · exact clause936 P h v0 v1 hp v4 v5 v7

private theorem clause938 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause77 P h v0 v1 v2 v3 hp v5
  · exact clause937 P h v0 v1 v2 v3 v4 hp v5 v6

private theorem clause939 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause938 P h v0 v1 v2 v3 v4 hp v5
  · exact clause935 P h v3 hp

private theorem clause940 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause939 P h v0 v1 v2 v3 hp v4

private theorem clause941 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause940 P h v0 v1 hp v2 v3
  · exact clause782 P h hp

private theorem clause942 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause941 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause943 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause86 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause87 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause944 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause47 P h v0 v1 v4 v5 hp v7
  · exact clause943 P h v0 v1 v2 v3 hp v6

private theorem clause945 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause113 P h v2 v3 hp v4 v5 v6
  · exact clause944 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause946 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause942 P h v0 hp v2
  · exact clause945 P h v0 hp v1 v2 v3 v4 v5

private theorem clause947 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause946 P h v0 v1 v2 v3 hp v4
  · exact clause935 P h v2 hp

private theorem clause948 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause947 P h v0 v1 v2 hp v3

private theorem clause949 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause948 P h v0 hp v1 v2
  · exact clause782 P h hp

private theorem clause950 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause949 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause951 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause65 P h v0 v1 v2 v3 hp v6
  · exact clause617 P h v0 v1 v4 v5 hp

private theorem clause952 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause113 P h v2 v3 hp v4 v5 v6
  · exact clause951 P h v0 v1 v2 v3 hp v4 v5

private theorem clause953 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause952 P h hp v0 v1 v2 v3 v4 v5
  · exact clause950 P h hp v2

private theorem clause954 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause953 P h v0 v1 v2 v3 hp v4
  · exact clause935 P h v2 hp

private theorem clause955 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause954 P h v0 v1 v2 hp v3

private theorem clause956 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause955 P h v0 hp v1 v2
  · exact clause782 P h hp

private theorem clause957 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause956 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause958 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause11 P h v0 v1 v4 v5 hp v7
  · exact clause389 P h v0 v1 v2 v3 hp v6

private theorem clause959 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause113 P h v2 v3 hp v4 v5 v6
  · exact clause958 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause960 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause959 P h v0 hp v1 v2 v3 v4 v5
  · exact clause957 P h hp v2

private theorem clause961 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause960 P h hp v0 v1 v2 v3 v4
  · exact clause950 P h hp v1

private theorem clause962 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause961 P h v0 v1 v2 hp v3
  · exact clause935 P h v1 hp

private theorem clause963 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause962 P h v0 v1 hp v2

private theorem clause964 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) (v1 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause963 P h hp v0 v1
  · exact clause782 P h hp

private theorem clause965 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 9 10 = true) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause964 P h v0 hp
  · exact clause569 P h hp

private theorem clause966 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 0 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause107 P h v2 v3 v4 v5 hp v7
  · exact clause48 P h v0 v1 v2 v3 v6 hp

private theorem clause967 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause923 P h v0 v1 hp v5
  · exact clause966 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause968 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause967 P h v0 v1 v2 hp v3 v4 v5
  · exact clause965 P h hp

private theorem clause969 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.sgn 0 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause968 P h v0 v1 v2 hp v3 v4

private theorem clause970 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause969 P h v0 v1 hp v2 v3
  · exact clause782 P h hp

private theorem clause971 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause970 P h v0 v1 v2 hp
  · exact clause569 P h hp

private theorem clause972 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause98 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause99 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause973 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause49 P h v0 v1 v2 v3 v6 hp
  · exact clause972 P h v2 v3 v4 v5 hp v7

private theorem clause974 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause973 P h v0 v1 v2 v3 hp v4 v5 v6
  · exact clause11 P h v0 v1 hp v4 v5 v6

private theorem clause975 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause974 P h v0 v1 v2 v3 v4 hp v5
  · exact clause971 P h v0 v1 hp

private theorem clause976 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause975 P h v0 v1 v2 hp v3 v4
  · exact clause965 P h hp

private theorem clause977 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause976 P h v0 v1 v2 hp v3

private theorem clause978 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause977 P h v0 v1 hp v2
  · exact clause782 P h hp

private theorem clause979 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause978 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause980 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause62 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause63 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause981 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause107 P h v2 v3 v4 v5 hp v7
  · exact clause980 P h v0 v1 v2 v3 v6 hp

private theorem clause982 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause17 P h v0 v1 hp v4 v5 v6
  · exact clause981 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause983 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause979 P h v0 hp
  · exact clause982 P h v0 hp v1 v2 v3 v4 v5

private theorem clause984 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause983 P h v0 v1 hp v2 v3 v4
  · exact clause965 P h hp

private theorem clause985 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause984 P h v0 v1 hp v2 v3

private theorem clause986 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause985 P h v0 hp v1 v2
  · exact clause782 P h hp

private theorem clause987 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause986 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause988 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 1 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 1 2
  · exact clause98 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause99 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause989 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 1 10 = -1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause988 P h v0 hp v1 v2 v3 v4
  · exact clause965 P h hp

private theorem clause990 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 1 10 = -1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause989 P h v0 v1 hp v2 v3

private theorem clause991 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.sgn 1 10 = -1) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause990 P h hp v0 v1 v2
  · exact clause782 P h hp

private theorem clause992 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.sgn 1 10 = -1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause991 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause993 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 1 10 = 1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause60 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause61 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause994 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = false) (v5 : P.sgn 0 10 = -1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause993 P h v0 v1 v2 v3 v5 hp
  · exact clause992 P h v4 hp

private theorem clause995 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = -1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause994 P h v0 v1 v2 v3 hp v5
  · exact clause617 P h v0 v1 hp v4 v5

private theorem clause996 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause987 P h v0 hp
  · exact clause995 P h v0 v1 v2 v3 v4 hp

private theorem clause997 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) : False := by
  cases hp : P.lt 0 9 10
  · exact clause979 P h v0 hp
  · exact clause996 P h v0 hp v1 v2 v3

private theorem clause998 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = true) : False := by
  cases hp : P.lt 1 9 10
  · exact clause997 P h v0 v1 hp v2
  · exact clause965 P h hp

private theorem clause999 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) (v1 : P.lt 1 8 10 = false) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause998 P h v0 v1 hp

private theorem clause1000 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = false) : False := by
  cases hp : P.lt 1 8 10
  · exact clause999 P h v0 hp
  · exact clause782 P h hp

private theorem clause1001 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause85 P h v0 v1 v2 v3 hp v6
  · exact clause605 P h v0 v1 v4 v5 hp

private theorem clause1002 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = true) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause1001 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause992 P h v4 hp

private theorem clause1003 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) : False := by
  cases hp : P.lt 0 8 10
  · exact clause1000 P h hp
  · exact clause1002 P h hp v0 v1 v2 v3 v4

private theorem clause1004 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) : False := by
  cases hp : P.lt 1 9 10
  · exact clause1003 P h v0 v1 hp v2 v3
  · exact clause965 P h hp

private theorem clause1005 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 8 10 = false) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause1004 P h v0 v1 v2 hp

private theorem clause1006 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = true) (v1 : P.lt 2 8 10 = false) : False := by
  cases hp : P.lt 1 8 10
  · exact clause1005 P h v0 hp v1
  · exact clause782 P h hp

private theorem clause1007 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = false) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause29 P h v0 v1 v4 v5 hp v7
  · exact clause369 P h v0 v1 v2 v3 hp v6

private theorem clause1008 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 1 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause1007 P h v0 hp v1 v2 v3 v4 v5 v6
  · exact clause1006 P h hp v3

private theorem clause1009 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause1008 P h v0 v1 v2 v3 v4 hp v5
  · exact clause992 P h v3 hp

private theorem clause1010 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 8 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause1000 P h hp
  · exact clause1009 P h hp v0 v1 v2 v3 v4

private theorem clause1011 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause1010 P h v0 hp v1 v2 v3
  · exact clause965 P h hp

private theorem clause1012 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 8 10 = false) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause1011 P h v0 v1 hp v2

private theorem clause1013 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) (v1 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause1012 P h hp v0 v1
  · exact clause782 P h hp

private theorem clause1014 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 2 8 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1013 P h v0 hp
  · exact clause569 P h hp

private theorem clause1015 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 10 = -1) : False := by
  cases hp : P.lt 10 0 1
  · exact clause74 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause75 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1016 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 0 10 = 1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause107 P h v2 v3 v4 v5 hp v7
  · exact clause1015 P h v0 v1 v2 v3 v6 hp

private theorem clause1017 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 0 10 = 1) (v6 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause1014 P h hp
  · exact clause1016 P h v0 v1 v2 v3 hp v4 v5 v6

private theorem clause1018 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause1000 P h hp
  · exact clause1017 P h hp v0 v1 v2 v3 v4 v5

private theorem clause1019 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 0 10 = 1) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause1018 P h v0 v1 hp v2 v3 v4
  · exact clause965 P h hp

private theorem clause1020 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 1 8 10 = false) (v2 : P.sgn 0 10 = 1) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause1019 P h v0 v1 hp v2 v3

private theorem clause1021 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 0 10 = 1) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause1020 P h v0 hp v1 v2
  · exact clause782 P h hp

private theorem clause1022 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 0 10 = 1) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1021 P h v0 v1 hp
  · exact clause569 P h hp

private theorem clause1023 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 0 10 = -1) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 10 0 2
  · exact clause32 P h v0 v1 v2 v3 v4 v5 hp
  · exact clause33 P h v0 v1 v2 v3 v4 v5 hp

private theorem clause1024 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 8 10 = true) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause1022 P h v1 hp
  · exact clause1023 P h v0 v1 v2 v3 hp v4

private theorem clause1025 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause1014 P h hp
  · exact clause1024 P h v0 v1 hp v2 v3

private theorem clause1026 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause1000 P h hp
  · exact clause1025 P h hp v0 v1 v2

private theorem clause1027 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) (v1 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause1026 P h v0 hp v1

private theorem clause1028 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 9 10 = false) : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1027 P h v0 hp
  · exact clause569 P h hp

private theorem clause1029 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 1 10 = -1) (v7 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 0 10 (by decide) with hp | hp
  · exact clause47 P h v0 v1 v4 v5 hp v7
  · exact clause84 P h v0 v1 v2 v3 hp v6

private theorem clause1030 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 0 9 10 = true) (v2 : P.lt 1 8 10 = false) (v3 : P.lt 1 9 10 = false) (v4 : P.lt 2 8 10 = true) (v5 : P.lt 2 9 10 = true) (v6 : P.sgn 2 10 = 1) : False := by
  rcases P.sgn_val 1 10 (by decide) with hp | hp
  · exact clause107 P h v2 v3 v4 v5 hp v6
  · exact clause1029 P h v0 v1 v2 v3 v4 v5 hp v6

private theorem clause1031 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 8 10 = true) (v4 : P.lt 2 9 10 = true) (v5 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 9 10
  · exact clause1028 P h hp
  · exact clause1030 P h v0 hp v1 v2 v3 v4 v5

private theorem clause1032 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 0 8 10 = true) (v1 : P.lt 1 8 10 = false) (v2 : P.lt 1 9 10 = false) (v3 : P.lt 2 9 10 = true) (v4 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 8 10
  · exact clause1014 P h hp
  · exact clause1031 P h v0 v1 v2 hp v3 v4

private theorem clause1033 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 1 9 10 = false) (v2 : P.lt 2 9 10 = true) (v3 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 0 8 10
  · exact clause1000 P h hp
  · exact clause1032 P h hp v0 v1 v2 v3

private theorem clause1034 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.lt 2 9 10 = true) (v2 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 9 10
  · exact clause1033 P h v0 hp v1 v2
  · exact clause965 P h hp

private theorem clause1035 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.lt 1 8 10 = false) (v1 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 2 9 10
  · exact clause905 P h hp
  · exact clause1034 P h v0 hp v1

private theorem clause1036 (P : Pattern tenVertex5) (h : Satisfies P) (v0 : P.sgn 2 10 = 1) : False := by
  cases hp : P.lt 1 8 10
  · exact clause1035 P h hp v0
  · exact clause782 P h hp

private theorem clause1037 (P : Pattern tenVertex5) (h : Satisfies P)  : False := by
  rcases P.sgn_val 2 10 (by decide) with hp | hp
  · exact clause1036 P h hp
  · exact clause569 P h hp

theorem ten_vertex_case_5 (P : Pattern tenVertex5) : ¬ Satisfies P := by
  intro h
  exact clause1037 P h
theorem ten_vertex_entry_5 : (instances 10)[5]? =
    some ("dumbbell_3_3_5_rot1", tenVertex5) := rfl

end Thrackle

#print axioms Thrackle.ten_vertex_case_5
#print axioms Thrackle.ten_vertex_entry_5
