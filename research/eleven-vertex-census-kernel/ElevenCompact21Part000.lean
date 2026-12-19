import ThrackleFormula.Spec

namespace Thrackle.CensusElevenCompact21

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false


def elevenVertex21 : Inst := ⟨11, #[(0, 1), (0, 2), (2, 1), (0, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 1)], [(0, [0, 1, 3]), (1, [0, 11, 2])]⟩

def crossesLegs {G : Inst} (P : Pattern G) (r z w e f : Nat) : Bool :=
  G.indep e f && meetsLeg P r e z f && meetsLeg P r f w e

def bit (b : Bool) : Int := if b then 1 else 0

theorem termParity {G : Inst} (P : Pattern G) (r z w e f : Nat)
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

theorem epsInParity (G : Inst) (e z : Nat) : epsIn G e z % 2 = 1 := by
  unfold epsIn
  split <;> decide

theorem epsOutParity (G : Inst) (e z : Nat) : epsOut G e z % 2 = 1 := by
  unfold epsOut
  split <;> decide

theorem bitsParity (a b c d e f : Bool)
    (h : (bit a + bit b + bit c + bit d) % 2 = (bit e - bit f) % 2) :
    (a ^^ b ^^ c ^^ d) = (e ^^ f) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> simp [bit] at h ⊢ <;> omega

theorem k2Parity {G : Inst} (P : Pattern G) (r z w a b c d : Nat)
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

noncomputable def chosenColours (P : Pattern elevenVertex21) (h : Satisfies P)
    (u a b r : Nat) (ht : IsTriangle elevenVertex21 u a b r) : Colouring :=
  Classical.choose (h.t u a b r ht)

theorem chosenColours_spec (P : Pattern elevenVertex21) (h : Satisfies P)
    (u a b r : Nat) (ht : IsTriangle elevenVertex21 u a b r) (e : Nat) (p q : Pt)
    (he : e < elevenVertex21.m) (ha : e ≠ a) (hb : e ≠ b) (hr : e ≠ r)
    (hp : isPt elevenVertex21 u a b r e p = true) (hq : isPt elevenVertex21 u a b r e q = true)
    (hlt : ptLt P e p q = true) :
    ((chosenColours P h u a b r ht).at elevenVertex21 e p !=
      (chosenColours P h u a b r ht).at elevenVertex21 e q) =
      (sideCounts P u a b r e p q a !=
      (sideCounts P u a b r e p q b != sideCounts P u a b r e p q r)) :=
  Classical.choose_spec (h.t u a b r ht) e p q he ha hb hr hp hq hlt


theorem boolCases (b : Bool) : b = true ∨ b = false := by
  cases b <;> simp

end Thrackle.CensusElevenCompact21
