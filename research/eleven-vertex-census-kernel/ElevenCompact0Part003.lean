import ElevenCompact0Part002

namespace Thrackle.CensusElevenCompact0

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem clause120 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 1 10 11 = true) (v1 : P.sgn 2 10 = -1) (v2 : P.sgn 1 10 = 1) : False := by
  have rev0 := P.not_lt 1 10 11 (by decide) (by decide) (by decide)
  have rev1 := P.sgn_anti 2 10 (by decide)
  have rev2 := P.sgn_anti 1 10 (by decide)
  have equation := k2Parity P 10 0 2 2 11 1 2 <|
    h.k2 10 (by decide) 0 2 2 11 1 2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  simp +decide [crossesLegs, meetsLeg, inside, precedes, place, Place.item, Inst.isAt,
    Inst.indep, Inst.touches, Inst.tail, Inst.head, elevenVertex0, ← rev0, v0, rev1, v1, rev2, v2] at equation

theorem rup124 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False :=
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause23 P h v1 rejected v2 v0 v5 v6)
  clause27 P h u172 v3 v0 v4 v6 v7

theorem rup125 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => rup124 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause20 P h v1 rejected v2 u174 v5 v0)
  clause37 P h u172 v3 u174 v4 v0 v6

theorem rup126 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False :=
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => rup125 P h rejected v1 v2 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause29 P h v0 v3 rejected v4 u375 v6)
  clause19 P h v1 v0 v2 u174 v5 u375

theorem rup127 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup126 P h rejected v1 v2 v0 v3 v4 v5)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => rup125 P h rejected v1 v2 v0 v3 v4 v5)
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause35 P h u172 v0 rejected v3 u375 v5)
  clause24 P h v1 u172 v2 u174 v4 u375

theorem rup128 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup127 P h rejected v1 v2 v0 v5 v6)
  clause55 P h u208 v3 v0 v4 v6 v7

theorem rup129 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 1 = true) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = -1) : False :=
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause24 P h v1 v3 v2 rejected v6 v0)
  clause40 P h v3 v4 u174 v5 v0 v7

theorem rup130 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False :=
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => rup129 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause42 P h v0 v3 rejected v4 u375 v6)
  clause23 P h v1 v0 v2 u174 v5 u375

theorem rup131 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) : False :=
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup130 P h rejected v1 v2 v3 v4 v5 v6)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => clause32 P h u172 v3 v0 v4 rejected v6)
  clause19 P h v1 u172 v2 v0 v5 u375

theorem rup132 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = -1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => rup131 P h rejected v1 v2 v3 v0 v4 v5)
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup130 P h rejected v1 v2 v3 v0 v4 v5)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => clause20 P h v1 u172 v2 u174 v4 rejected)
  clause34 P h u172 v3 u174 v0 u375 v5

theorem rup133 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = -1) : False :=
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup128 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause49 P h rejected v3 u210 v4 v0 v6)
  rup132 P h u210 v1 v2 u208 v5 v0

theorem rup134 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause33 P h rejected v4 v3 v5 v0 v7)
  clause24 P h v1 u172 v2 v3 v6 v0

theorem rup135 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) : False :=
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => rup134 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause41 P h rejected v3 v0 v4 u375 v6)
  clause20 P h v1 u172 v2 v0 v5 u375

theorem rup136 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) : False :=
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => rup135 P h rejected v1 v2 v3 v4 v5 v6)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause39 P h v0 v3 u174 v4 rejected v6)
  clause23 P h v1 v0 v2 u174 v5 u375

theorem rup137 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 7 = 1) : False :=
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => rup135 P h rejected v1 v2 v3 v0 v4 v5)
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup136 P h rejected v1 v2 v3 v0 v4 v5)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause19 P h v1 u172 v2 u174 v4 rejected)
  clause31 P h u172 v3 u174 v0 u375 v5

theorem rup138 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = -1) : False :=
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup133 P h rejected v1 v2 v3 v4 v5 v6)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => clause57 P h v0 v3 rejected v4 u376 v6)
  rup137 P h u210 v1 v2 v0 v5 u376

theorem rup139 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 5 = -1) (v7 : P.sgn 0 7 = 1) : False :=
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => clause28 P h v3 v4 v0 v5 rejected v7)
  clause19 P h v1 v3 v2 v0 v6 u375

theorem rup140 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => rup139 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause30 P h v0 v3 u174 v4 rejected v6)
  clause20 P h v1 v0 v2 u174 v5 u375

theorem rup141 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup140 P h rejected v1 v2 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause38 P h u172 v3 rejected v4 v0 v6)
  clause23 P h v1 u172 v2 u174 v5 v0

theorem rup142 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup140 P h rejected v1 v2 v3 v4 v0 v5)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => rup141 P h rejected v1 v2 v3 v4 v0 v5)
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause36 P h u172 v3 rejected v4 u375 v5)
  clause24 P h v1 u172 v2 u174 v0 u375

theorem rup143 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 8 = -1) : False :=
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup138 P h rejected v1 v2 v3 v4 v0 v5)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup133 P h rejected v1 v2 v3 v4 v0 v5)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup142 P h v0 v1 v2 u208 rejected u376)
  clause47 P h u208 v3 u210 v4 u376 v5

theorem rup144 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 8 = -1) : False :=
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => rup143 P h rejected v0 v2 v3 v4 v6)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v5)
  clause11 P h v1 v0 u102 v2 v5 u374

theorem rup145 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause15 P h v1 rejected v2 v0 v5 v6)
  clause36 P h u172 v3 v0 v4 v6 v7

theorem rup146 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => rup145 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause30 P h rejected v3 u174 v4 v0 v6)
  clause18 P h v1 u172 v2 u174 v5 v0

theorem rup147 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False :=
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => rup146 P h rejected v1 v2 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause17 P h v1 v0 v2 rejected v5 u375)
  clause38 P h v0 v3 u174 v4 u375 v6

theorem rup148 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup147 P h rejected v1 v2 v3 v0 v4 v5)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => rup146 P h rejected v1 v2 v3 v0 v4 v5)
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause28 P h u172 v3 rejected v0 u375 v5)
  clause16 P h v1 u172 v2 u174 v4 u375

theorem rup149 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) : False :=
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => clause47 P h v0 v3 rejected v4 v6 v7)
  rup148 P h u210 v1 v2 v0 v5 v6

theorem rup150 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause31 P h v3 v4 rejected v5 v0 v7)
  clause16 P h v1 v3 v2 u174 v6 v0

theorem rup151 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False :=
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => rup150 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause33 P h v0 v3 rejected v4 u375 v6)
  clause15 P h v1 v0 v2 u174 v5 u375

theorem rup152 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup151 P h rejected v1 v2 v3 v4 v5 v6)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause18 P h v1 u172 v2 v0 v5 rejected)
  clause41 P h u172 v3 v0 v4 u375 v6

theorem rup153 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup151 P h rejected v1 v2 v0 v3 v4 v5)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => rup152 P h rejected v1 v2 v0 v3 v4 v5)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause39 P h u172 v0 u174 v3 rejected v5)
  clause17 P h v1 u172 v2 u174 v4 u375

theorem rup154 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup149 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup153 P h u208 v1 v2 rejected v5 v0)
  clause57 P h u208 v3 u210 v4 v0 v6

theorem rup155 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 2 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause27 P h rejected v4 v3 v5 v0 v7)
  clause17 P h v1 u172 v2 v3 v6 v0

theorem rup156 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False :=
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => rup155 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause35 P h rejected v3 v0 v4 u375 v6)
  clause15 P h v1 u172 v2 v0 v5 u375

theorem rup157 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => rup156 P h rejected v1 v2 v3 v4 v5 v6)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause18 P h v1 v0 v2 u174 v5 rejected)
  clause37 P h v0 v3 u174 v4 u375 v6

theorem rup158 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => rup156 P h rejected v1 v2 v0 v3 v4 v5)
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup157 P h rejected v1 v2 v0 v3 v4 v5)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => clause16 P h v1 u172 v2 u174 v4 rejected)
  clause29 P h u172 v0 u174 v3 u375 v5

theorem rup159 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup154 P h rejected v1 v2 v3 v4 v5 v6)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause55 P h rejected v3 v0 v4 u376 v6)
  rup158 P h u208 v1 v2 v0 v5 u376

theorem rup160 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = -1) : False :=
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause34 P h v3 v4 v0 v5 rejected v7)
  clause16 P h v1 v3 v2 v0 v6 u375

theorem rup161 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False :=
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => rup160 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => clause32 P h v0 v3 u174 v4 rejected v6)
  clause15 P h v1 v0 v2 u174 v5 u375

theorem rup162 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup161 P h rejected v1 v2 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause40 P h u172 v3 rejected v4 v0 v6)
  clause18 P h v1 u172 v2 u174 v5 v0

theorem rup163 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup161 P h rejected v0 v1 v2 v3 v4 v5)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => rup162 P h rejected v0 v1 v2 v3 v4 v5)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause42 P h u172 v2 rejected v3 u375 v5)
  clause17 P h v0 u172 v1 u174 v4 u375

theorem rup164 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = -1) : False :=
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup159 P h rejected v0 v1 v2 v3 v4 v5)
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup154 P h rejected v0 v1 v2 v3 v4 v5)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause49 P h rejected v2 u210 v3 u376 v5)
  rup163 P h v0 v1 u208 u210 v4 u376

theorem rup165 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 8 = -1) : False :=
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v4)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup144 P h rejected v1 v0 v2 v3 v4 v5)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => clause7 P h v1 u136 u102 v0 v4 rejected)
  rup164 P h u136 v0 v2 v3 u374 v5

theorem rup166 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = -1) (v7 : P.sgn 0 7 = -1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause22 P h v1 rejected v2 v0 v5 v6)
  clause42 P h u172 v3 v0 v4 v6 v7

theorem rup167 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False :=
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => rup166 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause25 P h v1 rejected v2 u174 v5 v0)
  clause32 P h u172 v3 u174 v4 v0 v6

theorem rup168 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False :=
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => rup167 P h rejected v1 v2 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause26 P h v1 v0 v2 rejected v5 u375)
  clause40 P h v0 v3 u174 v4 u375 v6

theorem rup169 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) : False :=
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup168 P h rejected v1 v2 v3 v4 v5 v0)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => rup167 P h rejected v1 v2 v3 v4 v5 v0)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause34 P h u172 v3 rejected v4 u375 v0)
  clause21 P h v1 u172 v2 u174 v5 u375

theorem rup170 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = -1) : False :=
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup169 P h rejected v1 v2 v0 v3 v6)
  clause57 P h v0 v4 v3 v5 u376 v7

theorem rup171 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 7 0 1 = false) (v5 : P.lt 7 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause21 P h v1 v3 v2 rejected v6 v0)
  clause30 P h v3 v4 u174 v5 v0 v7

theorem rup172 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False :=
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => rup171 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => clause22 P h v1 v0 v2 rejected v5 u375)
  clause28 P h v0 v3 u174 v4 u375 v6

theorem rup173 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup172 P h rejected v1 v2 v3 v4 v5 v6)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => clause25 P h v1 u172 v2 v0 v5 rejected)
  clause36 P h u172 v3 v0 v4 u375 v6

theorem rup174 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup172 P h rejected v1 v2 v0 v3 v4 v5)
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => rup173 P h rejected v1 v2 v0 v3 v4 v5)
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause26 P h v1 u172 v2 u174 v4 rejected)
  clause38 P h u172 v0 u174 v3 u375 v5

theorem rup175 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup170 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => clause49 P h u208 v3 v0 v4 rejected v6)
  rup174 P h u208 v1 v2 v0 v5 u376

theorem rup176 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 6 0 2 = true) (v4 : P.lt 7 0 1 = true) (v5 : P.lt 7 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 7 = 1) : False :=
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => clause26 P h v1 v0 v2 v3 v6 rejected)
  clause41 P h v0 v4 v3 v5 u375 v7

theorem rup177 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False :=
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup176 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => clause22 P h v1 u172 v2 v0 v5 rejected)
  clause33 P h u172 v3 v0 v4 u375 v6

theorem rup178 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) : False :=
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => rup177 P h rejected v1 v2 v3 v4 v5 v6)
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause25 P h v1 rejected v2 u174 v5 v0)
  clause31 P h u172 v3 u174 v4 v0 v6

theorem rup179 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = 1) : False :=
  let u375 : P.sgn 0 6 = 1 := (P.sgn_val 0 6 (by decide)).resolve_right (fun rejected => rup178 P h rejected v1 v2 v0 v3 v4 v5)
  let u174 : P.lt 6 0 2 = false := (boolCases (P.lt 6 0 2)).resolve_left (fun rejected => rup177 P h rejected v1 v2 v0 v3 v4 v5)
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause21 P h v1 rejected v2 u174 v4 u375)
  clause39 P h u172 v0 u174 v3 u375 v5

theorem rup180 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup175 P h rejected v1 v2 v3 v4 v5 v6)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause47 P h rejected v3 u210 v4 v0 v6)
  rup179 P h u208 v1 v2 u210 v5 v0

theorem rup181 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 6 = 1) (v7 : P.sgn 0 7 = -1) : False :=
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause21 P h v1 rejected v2 v0 v5 v6)
  clause35 P h u172 v3 v0 v4 v6 v7

theorem rup182 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 6 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False :=
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => rup181 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u172 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause29 P h rejected v3 u174 v4 v0 v6)
  clause26 P h v1 u172 v2 u174 v5 v0

end Thrackle.CensusElevenCompact0
