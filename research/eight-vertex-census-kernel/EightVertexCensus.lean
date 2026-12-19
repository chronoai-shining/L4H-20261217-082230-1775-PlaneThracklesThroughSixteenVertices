import EightVertex0
import EightVertex1
import EightVertex2
import EightVertex3
import EightVertex4
import EightVertex5
import EightVertex6
import EightVertex7
import EightVertex8
import EightVertex9
import EightVertex10
import EightVertex11
import EightVertex12
import EightVertex13

namespace Thrackle

theorem eight_vertex_instances : instances 8 = [
      ("wedge_3_6_rot0", eightVertex0),
      ("wedge_3_6_rot1", eightVertex1),
      ("dumbbell_3_3_3_rot0", eightVertex2),
      ("dumbbell_3_3_3_rot1", eightVertex3),
      ("dumbbell_3_5_1_rot0", eightVertex4),
      ("dumbbell_3_5_1_rot1", eightVertex5),
      ("theta_1_2_6_rot0", eightVertex6),
      ("theta_1_2_6_rot1", eightVertex7),
      ("theta_1_4_4_rot0", eightVertex8),
      ("theta_1_4_4_rot1", eightVertex9),
      ("theta_2_3_4_rot0", eightVertex10),
      ("theta_2_3_4_rot1", eightVertex11),
      ("theta_3_3_3_rot0", eightVertex12),
      ("theta_3_3_3_rot1", eightVertex13)] := rfl

theorem instances_eight_excluded (G : Inst) (name : String)
    (hG : (name, G) ∈ instances 8) (P : Pattern G) : ¬ Satisfies P := by
  rw [eight_vertex_instances] at hG
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hG
  rcases hG with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact eight_vertex_case_0 P
  · exact eight_vertex_case_1 P
  · exact eight_vertex_case_2 P
  · exact eight_vertex_case_3 P
  · exact eight_vertex_case_4 P
  · exact eight_vertex_case_5 P
  · exact eight_vertex_case_6 P
  · exact eight_vertex_case_7 P
  · exact eight_vertex_case_8 P
  · exact eight_vertex_case_9 P
  · exact eight_vertex_case_10 P
  · exact eight_vertex_case_11 P
  · exact eight_vertex_case_12 P
  · exact eight_vertex_case_13 P

end Thrackle

#print axioms Thrackle.instances_eight_excluded
