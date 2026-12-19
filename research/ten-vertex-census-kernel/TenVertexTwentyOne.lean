import TenVertexTwenty
import TenVertex20Compact

namespace Thrackle

theorem ten_vertex_twenty_one_entries (i : Nat) (hi : i < 21) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  by_cases h20 : i = 20
  · subst i
    exact ⟨_, _, ten_vertex_entry_20, ten_vertex_case_20⟩
  · have h19 : i ≤ 19 := by omega
    apply ten_vertex_twenty_entries
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

end Thrackle

#print axioms Thrackle.ten_vertex_twenty_one_entries
