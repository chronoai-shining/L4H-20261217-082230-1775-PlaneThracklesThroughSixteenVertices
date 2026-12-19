import SevenVertex0
import SevenVertex1
import SevenVertex2
import SevenVertex3
import SevenVertex4
import SevenVertex5
import SevenVertex6
import SevenVertex7

namespace Thrackle

theorem seven_vertex_instances : instances 7 = [
      ("wedge_3_5_rot0", sevenVertex0),
      ("wedge_3_5_rot1", sevenVertex1),
      ("dumbbell_3_3_2_rot0", sevenVertex2),
      ("dumbbell_3_3_2_rot1", sevenVertex3),
      ("theta_1_2_5_rot0", sevenVertex4),
      ("theta_1_2_5_rot1", sevenVertex5),
      ("theta_2_3_3_rot0", sevenVertex6),
      ("theta_2_3_3_rot1", sevenVertex7)] := rfl

theorem instances_seven_excluded (G : Inst) (name : String)
    (hG : (name, G) ∈ instances 7) (P : Pattern G) : ¬ Satisfies P := by
  rw [seven_vertex_instances] at hG
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hG
  rcases hG with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact seven_vertex_case_0 P
  · exact seven_vertex_case_1 P
  · exact seven_vertex_case_2 P
  · exact seven_vertex_case_3 P
  · exact seven_vertex_case_4 P
  · exact seven_vertex_case_5 P
  · exact seven_vertex_case_6 P
  · exact seven_vertex_case_7 P

end Thrackle

#print axioms Thrackle.instances_seven_excluded
