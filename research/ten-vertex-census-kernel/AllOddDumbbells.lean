import K2CycleParity
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Thrackle

private def dumbbellModel (p q l : Nat) (rot : List (Nat × List Nat)) : Inst :=
  ⟨(dumbbell p q l).1, (dumbbell p q l).2.1, rot⟩

private theorem dumbbellModel_m (p q l : Nat) (rot : List (Nat × List Nat)) :
    (dumbbellModel p q l rot).m = p + l + q := by
  simp [dumbbellModel, dumbbell, Inst.m, Nat.add_assoc]

private theorem firstEndpoints (p q l : Nat) (rot : List (Nat × List Nat)) (i : Nat)
    (hi : i < p) :
    (dumbbellModel p q l rot).edges.getD i (0, 0) = (i, (i + 1) % p) := by
  simp only [dumbbellModel, dumbbell, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have hsum : i < p + l := by omega
  rw [List.getElem?_append_left (by simpa using hsum), List.getElem?_append_left (by simpa)]
  simp [hi]

private theorem secondVertex (p q l i : Nat) (hl : 0 < l) (hi : i < q) :
    ((if l = 0 then 0 else p + l - 1) :: List.range' (p + l) (q - 1))[i]! =
      p + l - 1 + i := by
  cases i with
  | zero => simp [Nat.ne_of_gt hl]
  | succ i =>
    have hk : i < q - 1 := by omega
    rw [List.getElem!_eq_getElem?_getD]
    simp [hk]
    omega

private theorem rotate_val_eq (q : Nat) (i : Fin q) :
    (finRotate q i).val = (i.val + 1) % q := by
  have := i.neZero
  rw [finRotate_apply, Fin.val_add]
  change (i.val + 1 % q) % q = (i.val + 1) % q
  exact Nat.add_mod_mod _ _ _

private theorem secondEndpoints (p q l : Nat) (hl : 0 < l)
    (rot : List (Nat × List Nat)) (i : Fin q) :
    (dumbbellModel p q l rot).edges.getD (p + l + i.val) (0, 0) =
      (p + l - 1 + i.val, p + l - 1 + (finRotate q i).val) := by
  have hq : 0 < q := i.pos
  simp only [dumbbellModel, dumbbell, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_append, List.length_map, List.length_range, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_range i.isLt, Option.map_some, Option.getD_some]
  rw [secondVertex p q l i.val hl i.isLt,
    secondVertex p q l ((i.val + 1) % q) hl (Nat.mod_lt _ hq)]
  rw [rotate_val_eq]

private theorem rotate_val_ne (q : Nat) (hq : 3 ≤ q) (i : Fin q) :
    (finRotate q i).val ≠ i.val := by
  rw [rotate_val_eq]
  have hi := i.isLt
  by_cases hit : i.val + 1 < q
  · rw [Nat.mod_eq_of_lt hit]
    omega
  · have hv : i.val + 1 = q := by omega
    rw [hv, Nat.mod_self]
    omega

/-- Both cycles of Filković’s dumbbell can have odd length only when the abstract crossing
pattern fails K2. The edge orientations are those of the author’s array. -/
theorem excludes_odd_dumbbell (p q l : Nat) (hp : 3 ≤ p) (hq : 3 ≤ q)
    (hop : p % 2 = 1) (hoq : q % 2 = 1) (hl : 0 < l) (rot : List (Nat × List Nat))
    (P : Pattern ⟨(dumbbell p q l).1, (dumbbell p q l).2.1, rot⟩) : ¬ Satisfies P := by
  change Pattern (dumbbellModel p q l rot) at P
  let G := dumbbellModel p q l rot
  have hsize := dumbbellModel_m p q l rot
  have base := firstEndpoints p q l rot 0 (by omega)
  have cutTail : G.tail 0 = 0 := congrArg Prod.fst base
  have cutHead : G.head 0 = 1 := (congrArg Prod.snd base).trans (Nat.mod_eq_of_lt (by omega))
  refine disjoint_odd_cycles_excluded P 0 (p - 3) (fun j => (j + 1) % p) (fun j => j + 1)
    (by omega) (by simpa using hoq) (by omega) (by rw [cutTail, cutHead]; decide)
    ?_ ?_ ?_ ?_ ?_ (finRotate q) (fun i => p + l - 1 + i.val) (fun i => p + l + i.val) ?_ ?_
  · rw [cutHead, Nat.mod_eq_of_lt (by omega)]
  · have h : p - 3 + 2 + 1 = p := by omega
    rw [cutTail, h, Nat.mod_self]
  · intro j hj
    have hin : j + 1 < p := by omega
    have endpoints := firstEndpoints p q l rot (j + 1) hin
    refine ⟨by omega, by omega, ?_, congrArg Prod.snd endpoints, ?_⟩
    · rw [Nat.mod_eq_of_lt hin]
      exact congrArg Prod.fst endpoints
    · rw [Nat.mod_eq_of_lt hin]
      by_cases ht : j + 1 + 1 < p
      · rw [Nat.mod_eq_of_lt ht]
        omega
      · have he : j + 1 + 1 = p := by omega
        rw [he, Nat.mod_self]
        omega
  · intro j hj
    omega
  · intro j hj
    rw [cutTail, cutHead, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro i
    have hi := i.isLt
    have endpoints := secondEndpoints p q l hl rot i
    have hrotate := rotate_val_ne q hq i
    have hrotateInv : ((finRotate q).symm i).val ≠ i.val := by
      intro he
      have he' : (finRotate q).symm i = i := Fin.eq_of_val_eq he
      have hr : finRotate q i = i := (congrArg (finRotate q) he').symm.trans ((finRotate q).apply_symm_apply i)
      exact hrotate (congrArg Fin.val hr)
    exact ⟨by omega, congrArg Prod.fst endpoints, congrArg Prod.snd endpoints, by omega, by omega⟩
  · intro j hj i
    have hj' := Nat.mod_lt (j + 1) (show 0 < p by omega)
    omega

end Thrackle

#print axioms Thrackle.excludes_odd_dumbbell
