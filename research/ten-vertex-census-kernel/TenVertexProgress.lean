import RupSplitTenVertex1
import RupSplitTenVertex4
import RupSplitTenVertex5
import RupSplitTenVertex6
import RupSplitTenVertex7
import RupSplitTenVertex10

namespace Thrackle

theorem checked_ten_vertex_entries (i : Nat) (hi : i ∈ [1, 4, 5, 6, 7, 10]) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, ten_vertex_entry_1, ten_vertex_case_1⟩
  · exact ⟨_, _, ten_vertex_entry_4, ten_vertex_case_4⟩
  · exact ⟨_, _, ten_vertex_entry_5, ten_vertex_case_5⟩
  · exact ⟨_, _, ten_vertex_entry_6, ten_vertex_case_6⟩
  · exact ⟨_, _, ten_vertex_entry_7, ten_vertex_case_7⟩
  · exact ⟨_, _, ten_vertex_entry_10, ten_vertex_case_10⟩

end Thrackle

#print axioms Thrackle.checked_ten_vertex_entries
