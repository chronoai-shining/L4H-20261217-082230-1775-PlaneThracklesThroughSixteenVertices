import K2CycleParity
import Mathlib.Logic.Equiv.Fin.Rotate

namespace Thrackle

private def fiveDumbbell (rotation : Nat) : Inst :=
  let (n, edges, rotations) := dumbbell 5 5 1
  ⟨n, edges, rotations[rotation]!⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem excludes_fiveDumbbell (rotation : Nat) (P : Pattern (fiveDumbbell rotation)) :
    ¬ Satisfies P := by
  refine disjoint_odd_cycles_excluded P 0 2 (fun j => (j + 1) % 5) (fun j => j + 1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (finRotate 5) (fun i => 5 + i.val) (fun i => 6 + i.val) ?_ ?_
  all_goals try simp only [Inst.m, Inst.tail, Inst.head, fiveDumbbell, dumbbell]
  all_goals decide +kernel

theorem ten_vertex_five_dumbbell_entries (i : Nat) (hi : i ∈ [12, 13]) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl
  · exact ⟨"dumbbell_5_5_1_rot0", fiveDumbbell 0, rfl, excludes_fiveDumbbell 0⟩
  · exact ⟨"dumbbell_5_5_1_rot1", fiveDumbbell 1, rfl, excludes_fiveDumbbell 1⟩

end Thrackle

#print axioms Thrackle.ten_vertex_five_dumbbell_entries
