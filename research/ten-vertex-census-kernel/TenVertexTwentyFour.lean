import TenVertexTwentyThree
import TenVertex23Compact

namespace Thrackle

theorem ten_vertex_twenty_four_entries (i : Nat) (hi : i < 24) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  by_cases h23 : i = 23
  · subst i
    exact ⟨_, _, ten_vertex_entry_23, ten_vertex_case_23⟩
  · exact ten_vertex_twenty_three_entries i (by omega)

end Thrackle

#print axioms Thrackle.ten_vertex_twenty_four_entries
