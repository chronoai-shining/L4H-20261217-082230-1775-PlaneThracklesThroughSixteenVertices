import ElevenCompact21Part004

namespace Thrackle.CensusElevenCompact21

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem rup241 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 7 = -1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup235 P h rejected v1 v2 v3 v0 v4)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup238 P h rejected v1 v2 v3 v0 v4)
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup171 P h u142 v1 u143 rejected)
  rup240 P h v0 u142 u143 v2 v3 u395 v4

theorem rup242 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause40 P h rejected v3 v0 v4 v6 v7)
  clause25 P h v1 u178 v2 v0 v5 v6

theorem rup243 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup242 P h rejected v0 v1 v2 v3 v4 v5 v6)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause50 P h rejected v2 u179 v3 v5 v6)
  clause22 P h v0 u178 v1 u179 v4 v5

theorem rup244 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = -1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup118 P h v0 v1 rejected v4)
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup241 P h rejected v1 v2 v3 v5)
  rup243 P h v0 u143 v2 v3 v4 u396 v5

theorem rup245 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause50 P h v0 v3 rejected v4 v6 v7)
  clause31 P h v1 v0 v2 u179 v5 v6

theorem rup246 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup245 P h rejected v1 v2 v3 v4 v0 v5 v6)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause40 P h u178 v3 rejected v4 v5 v6)
  clause28 P h v1 u178 v2 u179 v0 v5

theorem rup247 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 7 = -1) : False :=
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup244 P h rejected v1 v2 v3 v0 v4)
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup241 P h rejected v1 v2 v3 v4)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup246 P h v0 u142 rejected v2 v3 u396 v4)
  rup161 P h u142 v1 u143 v0

theorem rup248 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause40 P h rejected v3 v0 v4 v6 v7)
  clause23 P h v1 u178 v2 v0 v5 v6

theorem rup249 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup248 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause50 P h rejected v2 u179 v3 v5 v6)
  clause20 P h v1 u178 v0 u179 v4 v5

theorem rup250 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 7 = -1) : False :=
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup235 P h v0 v1 v2 v3 rejected v4)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup247 P h rejected v1 v2 v3 v4)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup177 P h rejected v1 v0 u395)
  rup249 P h v0 u142 v2 v3 u395 u396 v4

theorem rup251 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause50 P h v0 v3 rejected v4 v6 v7)
  clause33 P h v1 v0 v2 u179 v5 v6

theorem rup252 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup251 P h rejected v1 v2 v3 v0 v4 v5 v6)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause40 P h u178 v3 rejected v0 v5 v6)
  clause30 P h v1 u178 v2 u179 v4 v5

theorem rup253 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 1 7 = -1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup250 P h rejected v1 v0 v2 v3)
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup241 P h rejected v1 v0 v2 v3)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup247 P h rejected v1 v0 v2 v3)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup171 P h rejected v1 u143 u395)
  rup252 P h v2 u142 u143 v0 u395 u396 v3

theorem rup254 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 9 = -1) : False :=
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup225 P h rejected v1 v2 v3 v4 v5)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup229 P h rejected v0 u216 v2 v3 v5)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause108 P h v4 u405 rejected v0 u216)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup253 P h rejected v1 v0 u397)
  clause106 P h v4 u405 u397 u214 u216

theorem rup255 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause65 P h v2 rejected v1 v0 v5 v6)
  clause71 P h u252 v4 v0 v3 v6 v7

theorem rup256 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup255 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause60 P h v2 rejected v1 u251 v5 v0)
  clause77 P h u252 v4 u251 v3 v0 v6

theorem rup257 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup256 P h rejected v1 v2 v3 v4 v5 v6)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause64 P h v2 rejected v1 v0 v5 u406)
  clause69 P h u252 v4 v0 v3 u406 v6

theorem rup258 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup257 P h rejected v1 v2 v3 v4 v0 v5)
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup256 P h rejected v1 v2 v3 v4 v0 v5)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause79 P h rejected v4 u251 v3 u406 v5)
  clause61 P h v2 u252 v1 u251 v0 u406

theorem rup259 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 7 = 1) : False :=
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup194 P h v4 v1 v2 v3 v0 rejected v5)
  rup135 P h v0 v1 v2 v3 v4 u396 v5

theorem rup260 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 7 = 1) : False :=
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup161 P h v2 v1 v0 rejected)
  rup259 P h u395 v2 v0 v3 v4 v5

theorem rup261 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 7 = 1) : False :=
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup260 P h rejected v1 v0 v2 v3 v4)
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup177 P h v0 v1 u143 rejected)
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup141 P h v4 v0 u143 v2 v3 u395 rejected)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => rup151 P h rejected v0 u143 v2 v3 u395 u396 v4)
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause39 P h rejected v2 u179 v3 u396 v4)
  clause31 P h v0 u178 u143 u179 u395 u396

theorem rup262 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = 1) : False :=
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup155 P h v5 v1 v0 v2 v3 v4 rejected)
  rup138 P h v0 v1 v2 v3 v4 u396 v5

theorem rup263 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 7 = 1) : False :=
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup261 P h rejected v1 v2 v3 v4)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup118 P h u142 v1 rejected v0)
  rup262 P h u143 u142 v2 v3 v0 v4

theorem rup264 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 7 = 1) : False :=
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup132 P h v1 v0 v2 v3 v4 rejected v5)
  rup184 P h v2 v1 v0 v3 v4 u396 v5

theorem rup265 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 1 7 = 1) : False :=
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup261 P h rejected v1 v0 v2 v3)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup263 P h rejected v1 v0 v2 v3)
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup171 P h u142 v1 rejected u395)
  rup264 P h u143 u142 v0 v2 u395 v3

theorem rup266 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 9 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) : False :=
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup225 P h rejected v1 v2 v3 v4 v0)
  let u215 : P.lt 7 1 2 = false := (boolCases (P.lt 7 1 2)).resolve_left (fun rejected => rup254 P h rejected v1 v2 v3 v4 v0)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup258 P h rejected u215 u216 v2 v3 v0)
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause2 P h rejected u215 u216)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause103 P h v4 rejected u214 u405 u216 u215)
  rup265 P h u214 v1 u215 u397

theorem rup268 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause78 P h rejected v5 v3 v4 v0 v7)
  clause53 P h v2 u252 v1 v3 v6 v0

theorem rup269 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup268 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause57 P h v2 rejected v1 v0 v5 u406)
  clause70 P h u252 v4 v0 v3 u406 v6

theorem rup270 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup269 P h rejected v1 v2 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => clause52 P h v2 v0 v1 u251 v5 rejected)
  clause68 P h v0 v4 u251 v3 u406 v6

theorem rup271 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup269 P h rejected v1 v2 v3 v4 v0 v5)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup270 P h rejected v1 v2 v3 v4 v0 v5)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause56 P h v2 u252 v1 u251 v0 rejected)
  clause76 P h u252 v4 u251 v3 u406 v5

theorem rup272 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup265 P h rejected v1 v2 v0)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => clause2 P h u214 v2 rejected)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup271 P h rejected v2 u216 v3 v4 v6)
  rup196 P h u405 v1 v2 u216 v5

theorem rup273 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 0 7 = -1) (v3 : P.sgn 1 7 = -1) (v4 : P.sgn 2 7 = -1) : False :=
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause2 P h rejected v1 v0)
  clause103 P h v2 v3 u214 v4 v0 v1

theorem rup274 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup273 P h rejected v1 v4 v5 v0)
  rup271 P h v0 v1 u216 v2 v3 v6

theorem rup275 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => clause64 P h v2 v3 v1 rejected v6 v0)
  clause78 P h v3 v5 u251 v4 v0 v7

theorem rup276 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup275 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => clause76 P h v0 v4 rejected v3 u406 v6)
  clause65 P h v2 v0 v1 u251 v5 u406

theorem rup277 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup276 P h rejected v1 v2 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause61 P h v2 u252 v1 v0 v5 rejected)
  clause70 P h u252 v4 v0 v3 u406 v6

theorem rup278 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup277 P h rejected v1 v2 v3 v4 v0 v5)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup276 P h rejected v1 v2 v3 v4 v0 v5)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause68 P h u252 v4 u251 v3 rejected v5)
  clause60 P h v2 u252 v1 u251 v0 u406

theorem rup279 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 9 = 1) : False :=
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup272 P h rejected v1 v0 v2 v3 v4 v5)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup274 P h rejected v0 v2 v3 v4 u397 v5)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup278 P h u405 v0 rejected v2 v3 v5)
  rup196 P h u405 v1 v0 u216 v4

theorem rup280 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause108 P h v3 v4 rejected v0 v2)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup253 P h rejected v1 v0 u397)
  clause106 P h v3 v4 u397 u214 v2

theorem rup281 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause68 P h v3 v5 v0 v4 rejected v7)
  clause62 P h v2 v3 v1 v0 v6 u406

theorem rup282 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup281 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause63 P h v2 v0 v1 u251 v5 rejected)
  clause70 P h v0 v4 u251 v3 u406 v6

theorem rup283 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup282 P h rejected v1 v2 v3 v4 v5 v6)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause78 P h u252 v4 rejected v3 v0 v6)
  clause66 P h v2 u252 v1 u251 v5 v0

theorem rup284 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup282 P h rejected v1 v2 v3 v4 v0 v5)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup283 P h rejected v1 v2 v3 v4 v0 v5)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause67 P h v2 u252 v1 rejected v0 u406)
  clause76 P h u252 v4 u251 v3 u406 v5

theorem rup285 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 9 = 1) : False :=
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup279 P h rejected v1 v2 v3 v4 v5)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup280 P h u215 v1 v0 v4 rejected)
  rup284 P h u405 u215 v0 v2 v3 v5

theorem rup286 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause59 P h v2 v0 v1 rejected v5 v6)
  clause76 P h v0 v4 u251 v3 v6 v7

theorem rup287 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = -1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup286 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => clause54 P h v2 u252 v1 rejected v5 v0)
  clause70 P h u252 v4 u251 v3 v0 v6

theorem rup288 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup287 P h rejected v1 v2 v3 v4 v5 v6)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause55 P h v2 rejected v1 v0 v5 u406)
  clause78 P h u252 v4 v0 v3 u406 v6

theorem rup289 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup287 P h rejected v1 v2 v0 v3 v4 v5)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup288 P h rejected v1 v2 v0 v3 v4 v5)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause58 P h v2 rejected v1 u251 v4 u406)
  clause68 P h u252 v3 u251 v0 u406 v5

theorem rup290 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 9 = 1) : False :=
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup279 P h rejected v1 v0 v2 v3 v4)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup285 P h rejected v1 v0 v2 v3 v4)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause1 P h rejected u215 u216)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup289 P h v0 u215 u216 v2 rejected v4)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause102 P h v3 rejected u214 u405 u216 u215)
  rup224 P h u397 v1 u214 u215

theorem rup292 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = true) (v2 : P.lt 10 0 1 = true) (v3 : P.lt 10 0 2 = true) (v4 : P.sgn 0 10 = 1) (v5 : P.sgn 1 9 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u286 : P.lt 9 0 1 = true := (boolCases (P.lt 9 0 1)).resolve_right (fun rejected => clause3 P h rejected v0 v1)
  let u391 : P.sgn 0 9 = 1 := (P.sgn_val 0 9 (by decide)).resolve_right (fun rejected => clause111 P h rejected v5 u286 v6 v1 v0)
  clause7 P h u286 v2 v1 v3 u391 v4

theorem rup293 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => clause58 P h v2 v0 v1 rejected v5 v6)
  clause83 P h v0 v4 u251 v3 v6 v7

theorem rup294 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup293 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause55 P h v2 u252 v1 rejected v5 v0)
  clause73 P h u252 v4 u251 v3 v0 v6

theorem rup295 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup294 P h rejected v1 v2 v3 v4 v5 v6)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause54 P h v2 rejected v1 v0 v5 u406)
  clause81 P h u252 v4 v0 v3 u406 v6

theorem rup296 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup294 P h rejected v1 v0 v2 v3 v4 v5)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup295 P h rejected v1 v0 v2 v3 v4 v5)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause59 P h v0 rejected v1 u251 v4 u406)
  clause75 P h u252 v3 u251 v2 u406 v5

theorem rup297 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup296 P h rejected v2 v3 v4 v0 v6)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause108 P h v5 v0 rejected v2 u216)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup253 P h rejected v1 v2 u397)
  clause106 P h v5 v0 u397 u214 u216

theorem rup298 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = -1) : False :=
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause1 P h rejected v2 v0)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause102 P h v3 rejected u214 v4 v0 v2)
  rup224 P h u397 v1 u214 v2

theorem rup299 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.lt 9 1 2 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => clause67 P h v2 v3 v1 v0 v6 rejected)
  clause83 P h v3 v5 v0 v4 u406 v7

theorem rup300 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup299 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause66 P h v2 v0 v1 u251 v5 rejected)
  clause81 P h v0 v4 u251 v3 u406 v6

theorem rup301 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup300 P h rejected v1 v2 v3 v4 v5 v6)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause63 P h v2 u252 v1 rejected v5 v0)
  clause73 P h u252 v4 u251 v3 v0 v6

theorem rup302 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup301 P h rejected v1 v2 v3 v4 v0 v5)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup300 P h rejected v1 v2 v3 v4 v0 v5)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause75 P h u252 v4 rejected v3 u406 v5)
  clause62 P h v2 u252 v1 u251 v0 u406

end Thrackle.CensusElevenCompact21
