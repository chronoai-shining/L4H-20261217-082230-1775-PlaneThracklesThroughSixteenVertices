import AllOddDumbbells

namespace Thrackle

private def expectedCases (n : Nat) : List (Nat × Nat × Nat) :=
  (List.range (n + 1)).flatMap fun p =>
    ((List.range (n + 1)).filterMap fun q =>
      if 3 ≤ p ∧ p ≤ q ∧ p + q ≤ n ∧ p % 2 = 1 ∧ q % 2 = 1 then
        some (p, q, n + 1 - p - q)
      else none)

private def dumbbellRows (p q l : Nat) : List (String × Inst) :=
  let (n, edges, rots) := dumbbell p q l
  rots.zipIdx.map fun (rot, k) => (s!"dumbbell_{p}_{q}_{l}_rot{k}", ⟨n, edges, rot⟩)

private def expectedRows (n : Nat) : List (String × Inst) :=
  (expectedCases n).flatMap (fun (p, q, l) => dumbbellRows p q l)

/-- The rows of the author's census named by the odd–odd dumbbell parameters. -/
def oddDumbbellRows (n : Nat) : List (String × Inst) :=
  let names := (expectedRows n).map Prod.fst
  (instances n).filter (fun row => names.contains row.1)

local instance : DecidableEq Inst := fun ⟨n, edges, rot⟩ ⟨n', edges', rot'⟩ =>
  if h : n = n' ∧ edges = edges' ∧ rot = rot' then
    isTrue (by rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  else
    isFalse (by intro he; cases he; exact h ⟨rfl, rfl, rfl⟩)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
private theorem rows_eq : ∀ n : Fin 17,
    oddDumbbellRows n.val = expectedRows n.val := by
  decide +kernel

/-- Every odd–odd dumbbell row through order sixteen has no satisfying abstract crossing pattern. -/
theorem odd_dumbbell_rows_excluded (n : Fin 17) (name : String) (G : Inst)
    (hG : (name, G) ∈ oddDumbbellRows n.val) (P : Pattern G) : ¬ Satisfies P := by
  rw [rows_eq n] at hG
  change (name, G) ∈ (expectedCases n.val).flatMap (fun (p, q, l) => dumbbellRows p q l) at hG
  obtain ⟨⟨p, q, l⟩, hpql, hm⟩ := List.mem_flatMap.mp hG
  obtain ⟨p', _, hp'⟩ := List.mem_flatMap.mp hpql
  obtain ⟨q', _, he⟩ := List.mem_filterMap.mp hp'
  split at he
  next h =>
    have ⟨hp, hpq, hn, hop, hoq⟩ := h
    injection he with tripleEq
    cases tripleEq
    obtain ⟨⟨rot, k⟩, _, heq⟩ := List.mem_map.mp hm
    cases (congrArg Prod.snd heq).symm
    exact excludes_odd_dumbbell _ _ _ hp (hp.trans hpq) hop hoq (by omega) rot P
  next => contradiction

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem odd_dumbbell_rows_total :
    ((List.range 17).map (fun n => (oddDumbbellRows n).length)).sum = 112 := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem odd_dumbbell_rows_counts :
    (List.range 17).map (fun n => (oddDumbbellRows n).length) =
      [0, 0, 0, 0, 0, 0, 2, 2, 4, 4, 8, 8, 12, 12, 18, 18, 24] := by
  decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 0 in
theorem odd_dumbbell_rows_nodup : ∀ n : Fin 17, (oddDumbbellRows n.val).Nodup := by
  decide +kernel

end Thrackle

#print axioms Thrackle.odd_dumbbell_rows_excluded
#print axioms Thrackle.odd_dumbbell_rows_total
#print axioms Thrackle.odd_dumbbell_rows_counts
#print axioms Thrackle.odd_dumbbell_rows_nodup
