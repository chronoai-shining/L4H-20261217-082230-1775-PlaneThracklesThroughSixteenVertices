import TenVertexTwentyFour
import TenVertex24Compact

namespace Thrackle

theorem ten_vertex_twenty_five_entries (i : Nat) (hi : i < 25) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  by_cases h24 : i = 24
  · subst i
    exact ⟨_, _, ten_vertex_entry_24, ten_vertex_case_24⟩
  · exact ten_vertex_twenty_four_entries i (by omega)

end Thrackle

#print axioms Thrackle.ten_vertex_twenty_five_entries
