import ElevenVertexEleven
import ElevenVertex1Compact
import ElevenVertex5Compact

namespace Thrackle

theorem eleven_vertex_thirteen_entries (i : Nat)
    (hi : i ∈ [1, 5, 21, 2, 0, 6, 7, 8, 9, 12, 13, 16, 17]) :
    ∃ (name : String) (G : Inst), (instances 11)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  rcases List.mem_cons.mp hi with rfl | h
  · exact ⟨_, _, eleven_vertex_entry_1, eleven_vertex_case_1⟩
  rcases List.mem_cons.mp h with rfl | h
  · exact ⟨_, _, eleven_vertex_entry_5, eleven_vertex_case_5⟩
  · exact eleven_vertex_eleven_entries i h

end Thrackle

#print axioms Thrackle.eleven_vertex_thirteen_entries
