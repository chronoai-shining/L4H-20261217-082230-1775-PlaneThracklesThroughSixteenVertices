import TenVertexTwentySix
import TenVertex26Compact

namespace Thrackle

theorem ten_vertex_twenty_seven_entries (i : Nat) (hi : i < 27) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  by_cases h26 : i = 26
  · subst i
    exact ⟨_, _, ten_vertex_entry_26, ten_vertex_case_26⟩
  · exact ten_vertex_twenty_six_entries i (by omega)

end Thrackle

#print axioms Thrackle.ten_vertex_twenty_seven_entries
