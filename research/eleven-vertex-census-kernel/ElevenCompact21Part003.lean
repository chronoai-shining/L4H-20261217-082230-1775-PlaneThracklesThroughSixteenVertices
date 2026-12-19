import ElevenCompact21Part002

namespace Thrackle.CensusElevenCompact21

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem rup121 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause52 P h v2 rejected v1 v0 v5 v6)
  clause77 P h u252 v4 v0 v3 v6 v7

theorem rup122 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 8 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup121 P h rejected v1 v2 v3 v4 v0 v5 v6)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause71 P h rejected v4 u251 v3 v5 v6)
  clause57 P h v2 u252 v1 u251 v0 v5

theorem rup123 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 6 0 1 = true) (v3 : P.lt 6 1 2 = false) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 6 = -1) : False :=
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => clause31 P h rejected v2 v0 v3 v4 v5)
  rup118 P h u142 v1 v0 v4

theorem rup124 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 6 0 1 = true) (v4 : P.lt 6 1 2 = false) (v5 : P.sgn 1 6 = -1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup123 P h rejected v2 v3 v4 v0 v5)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => clause18 P h v1 rejected v2 u143 u394 v0)
  clause25 P h u142 v3 u143 v4 v0 v5

theorem rup125 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 6 0 1 = true) (v4 : P.lt 6 1 2 = false) (v5 : P.sgn 1 6 = -1) : False :=
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup124 P h rejected v1 v2 v3 v4 v5)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => clause23 P h v0 v3 rejected v4 u395 v5)
  clause16 P h v1 v0 v2 u143 u394 u395

theorem rup126 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause39 P h rejected v3 v0 v4 v5 v6)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup124 P h rejected v1 v2 u178 v0 v5)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup125 P h rejected v1 v2 u178 v0 v5)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => clause17 P h v1 u142 v2 rejected u394 u395)
  clause33 P h u142 u178 u143 v0 u395 v5

theorem rup127 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = false) (v4 : P.lt 6 0 1 = false) (v5 : P.lt 6 1 2 = true) (v6 : P.sgn 1 6 = -1) : False :=
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => clause20 P h rejected v4 v3 v5 v0 v6)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  clause17 P h v1 u142 v2 v3 u394 v0

theorem rup128 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 1 2 = true) (v5 : P.sgn 1 6 = -1) : False :=
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup127 P h rejected v1 v2 v0 v3 v4 v5)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup118 P h rejected v2 v0 u395)
  clause28 P h u142 v3 v0 v4 u395 v5

theorem rup129 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 6 0 1 = false) (v4 : P.lt 6 1 2 = true) (v5 : P.sgn 1 6 = -1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup128 P h rejected v1 v2 v3 v4 v5)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => clause30 P h v0 v3 u143 v4 rejected v5)
  clause18 P h v1 v0 v2 u143 u394 u395

theorem rup130 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = -1) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup126 P h rejected v1 v2 v3 v4 v0 v5)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause49 P h rejected v3 u179 v4 v0 v5)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup128 P h rejected v1 v2 u178 u179 v0)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup129 P h rejected v1 v2 u178 u179 v0)
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => clause16 P h v1 u142 v2 u143 u394 rejected)
  clause22 P h u142 u178 u143 u179 u395 v0

theorem rup131 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause41 P h v0 v3 rejected v4 v6 v7)
  clause19 P h v1 v0 v2 u179 v5 v6

theorem rup132 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup131 P h rejected v0 v1 v2 v3 v4 v5 v6)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause24 P h v0 u178 v1 rejected v4 v5)
  clause47 P h u178 v2 u179 v3 v5 v6

theorem rup133 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 7 = 1) : False :=
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup130 P h rejected v1 v2 v3 v4 v6)
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => clause16 P h v1 v0 v2 rejected u394 v5)
  rup132 P h v0 u143 v3 v4 v5 u396 v6

theorem rup134 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause34 P h v1 v0 v2 rejected v5 v6)
  clause47 P h v0 v3 u179 v4 v6 v7

theorem rup135 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup134 P h rejected v1 v2 v3 v4 v0 v5 v6)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause29 P h v1 u178 v2 rejected v0 v5)
  clause41 P h u178 v3 u179 v4 v5 v6

theorem rup136 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 7 = 1) : False :=
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup133 P h rejected v1 v2 v3 v4 v0 v5)
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup130 P h rejected v1 v2 v3 v4 v5)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup135 P h v0 u142 rejected v3 v4 u396 v5)
  clause17 P h v1 u142 v2 u143 u394 v0

theorem rup137 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause21 P h v1 rejected v2 v0 v5 v6)
  clause47 P h u178 v3 v0 v4 v6 v7

theorem rup138 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup137 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause26 P h v1 rejected v0 u179 v4 v5)
  clause41 P h u178 v2 u179 v3 v5 v6

theorem rup139 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 7 = 1) : False :=
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup130 P h rejected v1 v2 v3 v4 v5)
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup136 P h rejected v1 v2 v3 v4 v5)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause10 P h v1 v2 rejected)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup138 P h v0 rejected v3 v4 u395 u396 v5)
  clause18 P h v1 u142 v2 v0 u394 u395

theorem rup140 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause32 P h v1 v0 v2 rejected v5 v6)
  clause47 P h v0 v3 u179 v4 v6 v7

theorem rup141 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup140 P h rejected v1 v2 v3 v4 v5 v6 v0)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause27 P h v1 u178 v2 rejected v5 v6)
  clause41 P h u178 v3 u179 v4 v6 v0

theorem rup142 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) (v1 : P.lt 4 0 1 = true) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) : False :=
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup139 P h rejected v1 v2 v3 v4 v0)
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup130 P h rejected v1 v2 v3 v4 v0)
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup136 P h rejected v1 v2 v3 v4 v0)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup141 P h v0 rejected u143 v3 v4 u395 u396)
  rup118 P h u142 v2 u143 u395

theorem rup143 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup122 P h v5 v1 v2 v3 v4 rejected v6)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause79 P h rejected v4 v0 v3 u406 v6)
  clause53 P h v2 u252 v1 v0 v5 u406

theorem rup144 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup122 P h v0 v1 v2 v3 v4 rejected v5)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup143 P h rejected v1 v2 v3 v4 v0 v5)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause56 P h v2 rejected v1 u251 v0 u406)
  clause69 P h u252 v4 u251 v3 u406 v5

theorem rup145 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause43 P h rejected v3 v0 v4 v6 v7)
  clause27 P h v1 u178 v2 v0 v5 v6

theorem rup146 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup145 P h rejected v1 v2 v3 v4 v5 v6 v0)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause32 P h v1 rejected v2 u179 v5 v6)
  clause37 P h u178 v3 u179 v4 v6 v0

theorem rup147 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 1 6 = 1) (v8 : P.sgn 2 7 = 1) : False :=
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause107 P h v5 v8 v0 rejected v4)
  rup146 P h v0 v1 v2 u214 v3 v6 v7

theorem rup148 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => rup147 P h rejected v1 v2 v3 v4 v5 v6 v0 v7)
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause99 P h v5 u397 rejected v7 v4)
  rup141 P h u397 v1 v2 u214 v3 v6 v0

theorem rup149 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup123 P h v2 v1 v0 rejected v5 v6)
  clause45 P h v0 v3 u179 v4 v6 v7

theorem rup150 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause99 P h v5 rejected v0 v7 v4)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup118 P h rejected v1 v2 v6)
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup148 P h rejected u142 v2 v3 v4 v5 v6 v7)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup149 P h rejected v1 v2 v0 v3 v6 u396 u397)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause28 P h u142 u178 v2 rejected v6 u396)
  clause35 P h u178 v0 u179 v3 u396 u397

theorem rup151 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause28 P h v1 rejected v2 v0 v5 v6)
  clause49 P h u178 v3 v0 v4 v6 v7

theorem rup152 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 2 7 = 1) : False :=
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup118 P h rejected v1 v0 v5)
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup150 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup148 P h rejected u142 v0 v2 v3 v4 v5 v6)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause107 P h v4 v6 rejected u214 v3)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => rup151 P h rejected u142 v0 u214 v2 v5 u396 u397)
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause39 P h rejected u214 u179 v2 u396 u397)
  rup123 P h v0 v1 u178 u179 v5 u396

theorem rup153 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 4 = 1) (v1 : P.lt 4 0 1 = false) : False :=
  let u386 : P.sgn 0 4 = -1 := (P.sgn_val 0 4 (by decide)).resolve_left (fun rejected => clause97 P h rejected v0 v1)
  clause96 P h u386 v0

theorem rup154 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause25 P h v1 v0 v2 rejected v5 v6)
  clause49 P h v0 v3 u179 v4 v6 v7

theorem rup155 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup154 P h rejected v1 v2 v3 v4 v5 v6 v0)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause39 P h u178 v3 rejected v4 v6 v0)
  clause22 P h v1 u178 v2 u179 v5 v6

theorem rup156 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 7 = 1) : False :=
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause99 P h v4 v0 rejected v7 v3)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup152 P h rejected v1 v2 v3 v4 v5 v7)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup155 P h v0 rejected u143 u214 v2 v5 v6)
  let u106 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup139 P h u143 rejected v1 u214 v2 v0)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause14 P h u106 u142 v1 u143 rejected v5)
  rup153 P h u394 u106

theorem rup157 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause25 P h v1 rejected v2 v0 v5 v6)
  clause35 P h u178 v3 v0 v4 v6 v7

theorem rup158 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup157 P h rejected v0 v1 v2 v3 v4 v5 v6)
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause22 P h v0 rejected v1 u179 v4 v5)
  clause45 P h u178 v2 u179 v3 v5 v6

theorem rup159 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 1 5 = -1) : False :=
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause14 P h v0 v2 v1 v3 rejected v4)
  rup153 P h u394 v0

theorem rup160 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 1 5 = -1) : False :=
  let u394 : P.sgn 1 4 = -1 := (P.sgn_val 1 4 (by decide)).resolve_left (fun rejected => clause18 P h v0 v2 v1 v3 rejected v4)
  clause10 P h v0 v1 u394

theorem rup161 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.sgn 1 5 = -1) : False :=
  let u106 : P.lt 4 0 1 = true := (boolCases (P.lt 4 0 1)).resolve_right (fun rejected => rup159 P h rejected v1 v0 v2 v3)
  rup160 P h u106 v1 v0 v2 v3

theorem rup162 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup156 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup152 P h rejected v1 v2 v3 v4 v5 v6)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup161 P h rejected v1 u143 v5)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause107 P h v4 v6 u397 rejected v3)
  rup158 P h u142 u143 u214 v2 v5 v0 u397

theorem rup163 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause37 P h v0 v3 rejected v4 v6 v7)
  clause21 P h v1 v0 v2 u179 v5 v6

theorem rup164 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = -1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup163 P h rejected v1 v2 v3 v4 v5 v6 v0)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause43 P h u178 v3 rejected v4 v6 v0)
  clause26 P h v1 u178 v2 u179 v5 v6

theorem rup165 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = -1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = -1) (v7 : P.sgn 1 6 = 1) (v8 : P.sgn 2 7 = 1) : False :=
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause107 P h v5 v8 v0 rejected v4)
  rup164 P h v0 v1 v2 u214 v3 v6 v7

theorem rup166 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => rup165 P h rejected v1 v2 v3 v4 v5 v0 v6 v7)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup138 P h v2 v1 rejected v3 v0 v6 u397)
  clause99 P h v5 u397 u214 v7 v4

theorem rup167 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup152 P h rejected v1 v2 v3 v4 v0 v5)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup161 P h rejected v1 u143 v0)
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup162 P h rejected v1 v2 v3 v4 v0 v5)
  rup166 P h v0 u142 u143 v2 v3 v4 u396 v5

theorem rup168 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 1 2 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 1 5 = 1) : False :=
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause12 P h v1 v0 v2 v3 rejected v4)
  rup153 P h u394 v1

theorem rup169 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause107 P h v5 v7 rejected v0 v4)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup167 P h rejected v1 v3 v4 v5 v7)
  let u106 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup142 P h u397 rejected v1 v0 v3)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup135 P h u395 rejected v2 v0 v3 v6 u397)
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause12 P h u106 u142 v1 v2 rejected u395)
  rup153 P h u394 u106

theorem rup170 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 0 1 = false) (v3 : P.lt 5 1 2 = true) (v4 : P.sgn 1 5 = 1) : False :=
  let u394 : P.sgn 1 4 = -1 := (P.sgn_val 1 4 (by decide)).resolve_left (fun rejected => clause16 P h v0 v2 v1 v3 rejected v4)
  clause10 P h v0 v1 u394

theorem rup171 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.sgn 1 5 = 1) : False :=
  let u106 : P.lt 4 0 1 = true := (boolCases (P.lt 4 0 1)).resolve_right (fun rejected => rup168 P h v0 rejected v1 v2 v3)
  rup170 P h u106 v1 v0 v2 v3

theorem rup172 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause34 P h v1 rejected v2 v0 v5 v6)
  clause37 P h u178 v3 v0 v4 v6 v7

theorem rup173 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => rup172 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause29 P h v1 rejected v0 u179 v4 v5)
  clause43 P h u178 v2 u179 v3 v5 v6

theorem rup174 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 2 7 = 1) : False :=
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup169 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup167 P h rejected v1 v2 v3 v4 v6)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause99 P h v4 rejected u214 v6 v3)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup173 P h v0 rejected u214 v2 u395 v5 u397)
  rup171 P h u142 v1 v0 u395

theorem rup175 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 1 5 = 1) : False :=
  let u394 : P.sgn 1 4 = -1 := (P.sgn_val 1 4 (by decide)).resolve_left (fun rejected => clause17 P h v0 v2 v1 v3 rejected v4)
  clause10 P h v0 v1 u394

theorem rup176 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 5 1 2 = false) (v4 : P.sgn 1 5 = 1) : False :=
  let u394 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause13 P h v0 v2 v1 v3 rejected v4)
  rup153 P h u394 v0

theorem rup177 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.sgn 1 5 = 1) : False :=
  let u106 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup175 P h rejected v1 v0 v2 v3)
  rup176 P h u106 v1 v0 v2 v3

theorem rup178 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause19 P h v1 rejected v2 v0 v5 v6)
  clause43 P h u178 v3 v0 v4 v6 v7

theorem rup179 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup178 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause24 P h v1 rejected v2 u179 v4 v5)
  clause37 P h u178 v0 u179 v3 v5 v6

theorem rup180 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 6 = 1) (v8 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause99 P h v5 rejected v0 v8 v4)
  rup179 P h v0 v1 v2 v3 v6 v7 u397

end Thrackle.CensusElevenCompact21
