import TenVertexNineteen
import TenVertex19

namespace Thrackle

theorem ten_vertex_twenty_entries (i : Nat)
    (hi : i ∈ [19, 18, 17, 16, 15, 9, 8, 2, 0, 3, 1, 4, 5, 6, 7, 10, 11, 12, 13, 14]) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  rcases List.mem_cons.mp hi with rfl | h
  · exact ⟨_, _, ten_vertex_entry_19, ten_vertex_case_19⟩
  · exact ten_vertex_nineteen_entries i h

end Thrackle

#print axioms Thrackle.ten_vertex_twenty_entries
