import TenVertexTwentySeven
import TenVertex27Compact

namespace Thrackle

theorem ten_vertex_census_length : (instances 10).length = 28 := by decide

theorem ten_vertex_by_membership
    (checked : ∀ i < 28, ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P)
    (name : String) (G : Inst) (h : (name, G) ∈ instances 10) :
    ∀ P : Pattern G, ¬ Satisfies P := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp h
  obtain ⟨name', G', hrow, hproof⟩ := checked i (by simpa only [ten_vertex_census_length] using hi)
  rw [List.getElem?_eq_getElem hi, eq] at hrow
  cases hrow
  exact hproof

theorem ten_vertex_twenty_eight_entries (i : Nat) (hi : i < 28) :
    ∃ (name : String) (G : Inst), (instances 10)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  by_cases h27 : i = 27
  · subst i
    exact ⟨_, _, ten_vertex_entry_27, ten_vertex_case_27⟩
  · exact ten_vertex_twenty_seven_entries i (by omega)

theorem ten_vertex_census_complete (name : String) (G : Inst)
    (h : (name, G) ∈ instances 10) (P : Pattern G) : ¬ Satisfies P :=
  ten_vertex_by_membership ten_vertex_twenty_eight_entries name G h P

end Thrackle

#print axioms Thrackle.ten_vertex_census_length
#print axioms Thrackle.ten_vertex_census_complete
