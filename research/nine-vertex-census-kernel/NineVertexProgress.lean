import RupSplitNineVertex0
import RupNineVertex1
import RupSplitNineVertex2
import RupSplitNineVertex3
import RenderedNineVertex4
import RenderedNineVertex5
import RupSplitNineVertex7
import RupSplitNineVertex11
namespace Thrackle

theorem checked_nine_vertex_entries (i : Nat) (hi : i ∈ [0, 1, 2, 3, 4, 5, 7, 11]) :
    ∃ (name : String) (G : Inst), (instances 9)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, nine_vertex_entry_0, nine_vertex_case_0⟩
  · exact ⟨_, _, nine_vertex_entry_1, nine_vertex_case_1⟩
  · exact ⟨_, _, nine_vertex_entry_2, nine_vertex_case_2⟩
  · exact ⟨_, _, nine_vertex_entry_3, nine_vertex_case_3⟩
  · exact ⟨_, _, nine_vertex_entry_4, nine_vertex_case_4⟩
  · exact ⟨_, _, nine_vertex_entry_5, nine_vertex_case_5⟩
  · exact ⟨_, _, nine_vertex_entry_7, nine_vertex_case_7⟩
  · exact ⟨_, _, nine_vertex_entry_11, nine_vertex_case_11⟩
end Thrackle
#print axioms Thrackle.checked_nine_vertex_entries
