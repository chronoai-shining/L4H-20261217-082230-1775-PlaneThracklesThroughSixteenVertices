import EightVertex0
import EightVertex1

namespace Thrackle

theorem eight_vertex_figure_eight_instances :
    (instances 8).take 2 = [("wedge_3_6_rot0", eightVertex0), ("wedge_3_6_rot1", eightVertex1)] := rfl

theorem eight_vertex_figure_eights_excluded (G : Inst) (name : String)
    (hG : (name, G) ∈ (instances 8).take 2) (P : Pattern G) : ¬ Satisfies P := by
  rw [eight_vertex_figure_eight_instances] at hG
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hG
  rcases hG with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact eight_vertex_case_0 P
  · exact eight_vertex_case_1 P

end Thrackle

#print axioms Thrackle.eight_vertex_figure_eights_excluded
