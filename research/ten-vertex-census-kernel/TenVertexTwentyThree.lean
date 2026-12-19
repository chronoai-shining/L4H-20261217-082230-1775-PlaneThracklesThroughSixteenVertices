import TenVertexTwentyTwo
import TenVertex22Compact

namespace Thrackle

theorem ten_vertex_twenty_three_entries (i : Nat) (hi : i < 23) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  by_cases h22 : i = 22
  · subst i
    exact ⟨_, _, ten_vertex_entry_22, ten_vertex_case_22⟩
  · exact ten_vertex_twenty_two_entries i (by omega)

end Thrackle

#print axioms Thrackle.ten_vertex_twenty_three_entries
