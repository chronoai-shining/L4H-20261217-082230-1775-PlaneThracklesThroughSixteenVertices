import ElevenVertexTen
import ElevenVertex21Compact

namespace Thrackle

theorem eleven_vertex_eleven_entries (i : Nat)
    (hi : i ∈ [21, 2, 0, 6, 7, 8, 9, 12, 13, 16, 17]) :
    ∃ (name : String) (G : Inst), (instances 11)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  rcases List.mem_cons.mp hi with rfl | hd
  · exact ⟨_, _, eleven_vertex_entry_21, eleven_vertex_case_21⟩
  · exact eleven_vertex_ten_entries i hd

end Thrackle

#print axioms Thrackle.eleven_vertex_eleven_entries
