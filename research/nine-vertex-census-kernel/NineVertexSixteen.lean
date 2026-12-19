import RupSplitNineVertex0
import RupNineVertex1
import RupSplitNineVertex2
import RupSplitNineVertex3
import RenderedNineVertex4
import RenderedNineVertex5
import RupSplitNineVertex6
import RupSplitNineVertex7
import TriangleNineVertex8
import TriangleNineVertex9
import RupSplitNineVertex11
import RupSplitNineVertex13
import TriangleNineVertex10
import RupSplitNineVertex15
import RupSplitNineVertex16
import RupSplitNineVertex19

namespace Thrackle

theorem checked_nine_vertex_entries_sixteen (i : Nat) (hi : i ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 16, 19]) :
    ∃ (name : String) (G : Inst), (instances 9)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, nine_vertex_entry_0, nine_vertex_case_0⟩
  · exact ⟨_, _, nine_vertex_entry_1, nine_vertex_case_1⟩
  · exact ⟨_, _, nine_vertex_entry_2, nine_vertex_case_2⟩
  · exact ⟨_, _, nine_vertex_entry_3, nine_vertex_case_3⟩
  · exact ⟨_, _, nine_vertex_entry_4, nine_vertex_case_4⟩
  · exact ⟨_, _, nine_vertex_entry_5, nine_vertex_case_5⟩
  · exact ⟨_, _, nine_vertex_entry_6, nine_vertex_case_6⟩
  · exact ⟨_, _, nine_vertex_entry_7, nine_vertex_case_7⟩
  · exact ⟨_, _, nine_vertex_entry_8, nine_vertex_case_8⟩
  · exact ⟨_, _, nine_vertex_entry_9, nine_vertex_case_9⟩
  · exact ⟨_, _, nine_vertex_entry_10, nine_vertex_case_10⟩
  · exact ⟨_, _, nine_vertex_entry_11, nine_vertex_case_11⟩
  · exact ⟨_, _, nine_vertex_entry_13, nine_vertex_case_13⟩
  · exact ⟨_, _, nine_vertex_entry_15, nine_vertex_case_15⟩
  · exact ⟨_, _, nine_vertex_entry_16, nine_vertex_case_16⟩
  · exact ⟨_, _, nine_vertex_entry_19, nine_vertex_case_19⟩

end Thrackle

#print axioms Thrackle.checked_nine_vertex_entries_sixteen
