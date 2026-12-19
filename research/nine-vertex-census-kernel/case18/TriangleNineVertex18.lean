import NineCase18Part020

namespace Thrackle

theorem nine_vertex_case_18 (P : Pattern nineVertex18) : ¬ Satisfies P := by
  intro h
  exact Case18.clause127194 P h

theorem nine_vertex_entry_18 : (instances 9)[18]? =
    some ("theta_3_3_4_rot0", nineVertex18) := rfl

end Thrackle

#print axioms Thrackle.nine_vertex_case_18
#print axioms Thrackle.nine_vertex_entry_18
