import ElevenCompact21Part007

namespace Thrackle

open CensusElevenCompact21

theorem eleven_vertex_case_21 (P : Pattern elevenVertex21) : ¬ Satisfies P :=
  rup404 P

theorem eleven_vertex_entry_21 : (instances 11)[21]? =
    some ("theta_1_2_9_rot1", elevenVertex21) := rfl

end Thrackle

#print axioms Thrackle.eleven_vertex_case_21
#print axioms Thrackle.eleven_vertex_entry_21
