import TenCase3Part031

namespace Thrackle

open CensusTenCase3

theorem ten_vertex_case_3 (P : Pattern tenVertex3) : ¬ Satisfies P := by
  intro h
  exact clause75690 P h
theorem ten_vertex_entry_3 : (instances 10)[3]? =
    some ("wedge_5_6_rot1", tenVertex3) := rfl

end Thrackle

#print axioms Thrackle.ten_vertex_case_3
#print axioms Thrackle.ten_vertex_entry_3
