import EightVertexFigureEights
import EightVertex2
import EightVertex3

namespace Thrackle

theorem eight_vertex_first_four :
    (instances 8).take 4 = [
      ("wedge_3_6_rot0", eightVertex0), ("wedge_3_6_rot1", eightVertex1),
      ("dumbbell_3_3_3_rot0", eightVertex2), ("dumbbell_3_3_3_rot1", eightVertex3)] := rfl

theorem eight_vertex_first_four_excluded (G : Inst) (name : String)
    (hG : (name,G) ∈ (instances 8).take 4) (P : Pattern G) : ¬ Satisfies P := by
  rw [eight_vertex_first_four] at hG
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hG
  rcases hG with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact eight_vertex_case_0 P
  · exact eight_vertex_case_1 P
  · exact eight_vertex_case_2 P
  · exact eight_vertex_case_3 P

end Thrackle

#print axioms Thrackle.eight_vertex_first_four_excluded
