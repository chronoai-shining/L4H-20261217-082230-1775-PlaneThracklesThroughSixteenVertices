import TenVertexTwentyFive
import TenVertex25Compact

namespace Thrackle

theorem ten_vertex_twenty_six_entries (i : Nat) (hi : i < 26) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  by_cases h25 : i = 25
  · subst i
    exact ⟨_, _, ten_vertex_entry_25, ten_vertex_case_25⟩
  · exact ten_vertex_twenty_five_entries i (by omega)

end Thrackle

#print axioms Thrackle.ten_vertex_twenty_six_entries
