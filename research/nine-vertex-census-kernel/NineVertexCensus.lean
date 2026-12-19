import RupSplitNineVertex0
import RupNineVertex1
import RupSplitNineVertex2
import RupSplitNineVertex3
import RenderedNineVertex4
import RenderedNineVertex5
import RupSplitNineVertex6
import RupSplitNineVertex7
import TriangleNineVertex8
import TriangleNineVertex9
import TriangleNineVertex10
import RupSplitNineVertex11
import TriangleNineVertex12
import RupSplitNineVertex13
import TriangleNineVertex14
import RupSplitNineVertex15
import RupSplitNineVertex16
import TriangleNineVertex17
import TriangleNineVertex18
import RupSplitNineVertex19

namespace Thrackle

theorem nine_vertex_instances : instances 9 = [
    ("wedge_3_7_rot0", nineVertex0),
    ("wedge_3_7_rot1", nineVertex1),
    ("wedge_5_5_rot0", nineVertex2),
    ("wedge_5_5_rot1", nineVertex3),
    ("dumbbell_3_3_4_rot0", nineVertex4),
    ("dumbbell_3_3_4_rot1", nineVertex5),
    ("dumbbell_3_5_2_rot0", nineVertex6),
    ("dumbbell_3_5_2_rot1", nineVertex7),
    ("dumbbell_3_6_1_rot0", nineVertex8),
    ("dumbbell_3_6_1_rot1", nineVertex9),
    ("theta_1_2_7_rot0", nineVertex10),
    ("theta_1_2_7_rot1", nineVertex11),
    ("theta_1_4_5_rot0", nineVertex12),
    ("theta_1_4_5_rot1", nineVertex13),
    ("theta_2_3_5_rot0", nineVertex14),
    ("theta_2_3_5_rot1", nineVertex15),
    ("theta_2_4_4_rot0", nineVertex16),
    ("theta_2_4_4_rot1", nineVertex17),
    ("theta_3_3_4_rot0", nineVertex18),
    ("theta_3_3_4_rot1", nineVertex19)] := rfl

theorem instances_nine_excluded (G : Inst) (name : String)
    (hG : (name, G) ∈ instances 9) (P : Pattern G) : ¬ Satisfies P := by
  rw [nine_vertex_instances] at hG
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hG
  rcases hG with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact nine_vertex_case_0 P
  · exact nine_vertex_case_1 P
  · exact nine_vertex_case_2 P
  · exact nine_vertex_case_3 P
  · exact nine_vertex_case_4 P
  · exact nine_vertex_case_5 P
  · exact nine_vertex_case_6 P
  · exact nine_vertex_case_7 P
  · exact nine_vertex_case_8 P
  · exact nine_vertex_case_9 P
  · exact nine_vertex_case_10 P
  · exact nine_vertex_case_11 P
  · exact nine_vertex_case_12 P
  · exact nine_vertex_case_13 P
  · exact nine_vertex_case_14 P
  · exact nine_vertex_case_15 P
  · exact nine_vertex_case_16 P
  · exact nine_vertex_case_17 P
  · exact nine_vertex_case_18 P
  · exact nine_vertex_case_19 P

end Thrackle

#print axioms Thrackle.instances_nine_excluded
