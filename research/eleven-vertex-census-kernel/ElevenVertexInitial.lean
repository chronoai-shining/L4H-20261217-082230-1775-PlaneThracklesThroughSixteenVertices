import AllOddDumbbellCensus

namespace Thrackle

theorem eleven_vertex_census_length : (instances 11).length = 38 := by decide

theorem eleven_vertex_odd_dumbbell_length : (oddDumbbellRows 11).length = 8 := by decide

theorem eleven_vertex_odd_dumbbell_excluded (name : String) (G : Inst)
    (h : (name, G) ∈ oddDumbbellRows 11) (P : Pattern G) : ¬ Satisfies P :=
  odd_dumbbell_rows_excluded ⟨11, by decide⟩ name G h P

end Thrackle

#print axioms Thrackle.eleven_vertex_census_length
#print axioms Thrackle.eleven_vertex_odd_dumbbell_length
#print axioms Thrackle.eleven_vertex_odd_dumbbell_excluded

namespace Thrackle

theorem eleven_vertex_odd_dumbbell_indices (i : Nat)
    (hi : i ∈ [6, 7, 8, 9, 12, 13, 16, 17]) :
    ∃ (name : String) (G : Inst), (instances 11)[i]? = some (name, G) ∧
      ∀ P : Pattern G, ¬ Satisfies P := by
  have hbound : i < (instances 11).length := by
    rw [eleven_vertex_census_length]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  let row := ((instances 11)[i]?).getD ("", ⟨0, #[], []⟩)
  have hrow : (instances 11)[i]? = some row := by
    simp [row, List.getElem?_eq_getElem hbound]
  have hf : row ∈ oddDumbbellRows 11 := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_of_getElem? hrow, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [row] <;> decide
  exact ⟨row.1, row.2, hrow, eleven_vertex_odd_dumbbell_excluded row.1 row.2 hf⟩

end Thrackle

#print axioms Thrackle.eleven_vertex_odd_dumbbell_indices
