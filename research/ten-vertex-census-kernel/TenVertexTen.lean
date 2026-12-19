import TenVertexProgress
import RupSplitTenVertex11
import RupSplitTenVertex14
import TenVertexFiveDumbbells

namespace Thrackle

theorem ten_vertex_ten_entries (i : Nat) (hi : i ∈ [1, 4, 5, 6, 7, 10, 11, 12, 13, 14]) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  have cases : i ∈ [1, 4, 5, 6, 7, 10] ∨ i ∈ [12, 13] ∨ i = 11 ∨ i = 14 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi ⊢
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rcases cases with first | paired | rfl | rfl
  · exact checked_ten_vertex_entries i first
  · exact ten_vertex_five_dumbbell_entries i paired
  · exact ⟨_, _, ten_vertex_entry_11, ten_vertex_case_11⟩
  · exact ⟨_, _, ten_vertex_entry_14, ten_vertex_case_14⟩

end Thrackle

#print axioms Thrackle.ten_vertex_ten_entries
