import ElevenCompact21Part003

namespace Thrackle.CensusElevenCompact21

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem rup181 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 2 7 = 1) : False :=
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup180 P h rejected v1 v2 v3 v4 v5 v6 v0 v7)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause107 P h v5 v7 rejected u214 v4)
  rup132 P h v1 v2 u214 v3 v6 v0 u397

theorem rup182 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) : False :=
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup174 P h rejected v1 v2 v3 v4 v0 v5)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup167 P h rejected v1 v2 v3 v4 v5)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup177 P h rejected v1 u143 u395)
  rup181 P h v0 u142 u143 v2 v3 v4 u395 v5

theorem rup183 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause20 P h v1 v0 v2 rejected v5 v6)
  clause39 P h v0 v3 u179 v4 v6 v7

theorem rup184 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup183 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause49 P h u178 v0 rejected v3 v5 v6)
  clause23 P h v1 u178 v2 u179 v4 v5

theorem rup185 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause107 P h v5 v8 rejected v0 v4)
  rup184 P h v0 v1 v2 v3 v6 v7 u397

theorem rup186 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause23 P h v1 rejected v2 v0 v5 v6)
  clause35 P h u178 v3 v0 v4 v6 v7

theorem rup187 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup186 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause45 P h rejected v2 u179 v3 v5 v6)
  clause20 P h v1 u178 v0 u179 v4 v5

theorem rup188 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 7 = 1) : False :=
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup185 P h rejected v1 v0 v2 v3 v4 v5 v6 v7)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause99 P h v4 rejected u214 v7 v3)
  rup187 P h v0 v1 u214 v2 v5 v6 u397

theorem rup189 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 7 = 1) : False :=
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup152 P h v0 v1 v2 v3 v4 rejected v5)
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup182 P h rejected v1 v2 v3 v4 v5)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup188 P h v0 rejected v2 v3 v4 u395 u396 v5)
  rup177 P h u142 v1 v0 u395

theorem rup190 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause35 P h v0 v3 rejected v4 v6 v7)
  clause30 P h v1 v0 v2 u179 v5 v6

theorem rup191 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup190 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause45 P h u178 v0 rejected v3 v5 v6)
  clause33 P h v1 u178 v2 u179 v4 v5

theorem rup192 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 1 2 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 1 5 = 1) (v7 : P.sgn 1 6 = -1) (v8 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause99 P h v5 rejected v0 v8 v4)
  rup191 P h v0 v1 v2 v3 v6 v7 u397

theorem rup193 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = false) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause39 P h rejected v3 v0 v4 v6 v7)
  clause33 P h v1 u178 v2 v0 v5 v6

theorem rup194 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup193 P h rejected v1 v2 v3 v0 v4 v5 v6)
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause30 P h v1 rejected v2 u179 v4 v5)
  clause49 P h u178 v3 u179 v0 v5 v6

theorem rup195 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 2 7 = 1) : False :=
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup192 P h rejected v1 v2 v0 v3 v4 v5 v6 v7)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup194 P h v0 v1 v2 u214 v5 v6 rejected)
  clause107 P h v4 v7 u397 u214 v3

theorem rup196 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 7 = -1) : False :=
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup182 P h rejected v1 v2 v3 v4 v0)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup167 P h rejected v1 v2 v3 v4 v0)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup189 P h rejected v1 v2 v3 v4 v0)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup171 P h rejected v1 u143 u395)
  rup195 P h v2 u142 u143 v3 v4 u395 u396 v0

theorem rup197 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup196 P h rejected v1 v0 v2 v5)
  rup144 P h u405 v0 v2 v3 v4 v6

theorem rup198 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause36 P h v0 v3 rejected v4 v6 v7)
  clause30 P h v1 v0 v2 u179 v5 v6

theorem rup199 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup198 P h rejected v1 v2 v3 v4 v5 v6 v0)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause33 P h v1 u178 v2 rejected v5 v6)
  clause46 P h u178 v3 u179 v4 v6 v0

theorem rup200 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause55 P h v2 v0 v1 rejected v5 v6)
  clause69 P h v0 v4 u251 v3 v6 v7

theorem rup201 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup200 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause79 P h u252 v4 rejected v3 v0 v6)
  clause58 P h v2 u252 v1 u251 v5 v0

theorem rup202 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup201 P h rejected v1 v2 v3 v4 v5 v6)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause59 P h v2 v0 v1 rejected v5 u406)
  clause77 P h v0 v4 u251 v3 u406 v6

theorem rup203 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup202 P h rejected v1 v2 v3 v4 v0 v5)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup201 P h rejected v1 v2 v3 v4 v0 v5)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => clause54 P h v2 u252 v1 rejected v0 u406)
  clause71 P h u252 v4 u251 v3 u406 v5

theorem rup204 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = 1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup177 P h v2 v1 rejected v0)
  rup199 P h v6 v2 u143 v3 v4 v0 v5

theorem rup205 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause28 P h v1 rejected v2 v0 v5 v6)
  clause46 P h u178 v3 v0 v4 v6 v7

theorem rup206 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 1 7 = 1) : False :=
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup204 P h rejected v1 v0 v2 v3 v4 v5)
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup161 P h v0 v1 rejected u395)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => rup205 P h rejected v0 u143 v2 v3 u395 v4 v5)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause31 P h v0 rejected u143 u179 u395 v4)
  clause36 P h u178 v2 u179 v3 v4 v5

theorem rup207 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause46 P h v0 v3 rejected v4 v6 v7)
  clause23 P h v1 v0 v2 u179 v5 v6

theorem rup208 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = -1) (v6 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup207 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause36 P h u178 v2 rejected v3 v5 v6)
  clause20 P h v1 u178 v0 u179 v4 v5

theorem rup209 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 6 = -1) (v5 : P.sgn 1 7 = 1) : False :=
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup206 P h rejected v1 v2 v3 v4 v5)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup118 P h u142 v1 v0 rejected)
  rup208 P h v0 u142 v2 v3 u395 v4 v5

theorem rup210 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = -1) (v7 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause22 P h v1 rejected v2 v0 v5 v6)
  clause46 P h u178 v3 v0 v4 v6 v7

theorem rup211 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = -1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => rup210 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause25 P h v1 rejected v2 u179 v5 v0)
  clause36 P h u178 v3 u179 v4 v0 v6

theorem rup212 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 7 = 1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup209 P h rejected v1 v2 v3 v0 v4)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup206 P h rejected v1 v2 v3 v0 v4)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup211 P h v0 u142 u143 v2 v3 rejected v4)
  rup171 P h u142 v1 u143 u395

theorem rup213 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause38 P h v0 v3 rejected v4 v6 v7)
  clause21 P h v1 v0 v2 u179 v5 v6

theorem rup214 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup213 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause26 P h v1 u178 v0 rejected v4 v5)
  clause44 P h u178 v2 u179 v3 v5 v6

theorem rup215 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = 1) : False :=
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup161 P h rejected v1 v0 v4)
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup212 P h rejected v1 v2 v3 v5)
  rup214 P h v0 u142 v2 v3 v4 u396 v5

theorem rup216 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause38 P h rejected v3 v0 v4 v6 v7)
  clause32 P h v1 u178 v2 v0 v5 v6

theorem rup217 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => rup216 P h rejected v1 v2 v3 v4 v0 v5 v6)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause44 P h rejected v3 u179 v4 v5 v6)
  clause27 P h v1 u178 v2 u179 v0 v5

theorem rup218 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 7 = 1) : False :=
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup215 P h rejected v1 v2 v3 v0 v4)
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup212 P h rejected v1 v2 v3 v4)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup118 P h rejected v1 u143 v0)
  rup217 P h v0 u142 u143 v2 v3 u396 v4

theorem rup219 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause29 P h v1 v0 v2 rejected v5 v6)
  clause38 P h v0 v3 u179 v4 v6 v7

theorem rup220 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup219 P h rejected v0 v1 v2 v3 v4 v5 v6)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause44 P h u178 v2 rejected v3 v5 v6)
  clause34 P h v0 u178 v1 u179 v4 v5

theorem rup221 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 7 = 1) : False :=
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup212 P h rejected v1 v2 v3 v4)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup218 P h rejected v1 v2 v3 v4)
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup177 P h v0 v1 rejected u395)
  rup220 P h v0 u143 v2 v3 u395 u396 v4

theorem rup222 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = 1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause24 P h v1 rejected v2 v0 v5 v6)
  clause38 P h u178 v3 v0 v4 v6 v7

theorem rup223 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = 1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => rup222 P h rejected v1 v2 v3 v0 v4 v5 v6)
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause19 P h v1 rejected v2 u179 v4 v5)
  clause44 P h u178 v3 u179 v0 v5 v6

theorem rup224 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = true) : False :=
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup212 P h rejected v1 v2 v3 v0)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup221 P h rejected v1 v2 v3 v0)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup218 P h rejected v1 v2 v3 v0)
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup171 P h u142 v1 rejected u395)
  rup223 P h v3 u142 u143 v2 u395 u396 v0

theorem rup225 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 9 0 2 = false) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 9 = -1) : False :=
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup197 P h rejected v1 v0 v2 v3 v4 v5)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup203 P h rejected u215 v0 v2 v3 v5)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause1 P h rejected u215 v0)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup224 P h rejected v1 u214 u215)
  clause102 P h v4 u397 u214 u405 v0 u215

theorem rup226 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 1 2 = true) (v5 : P.lt 9 0 2 = false) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => clause62 P h v2 v3 v1 v0 v6 rejected)
  clause69 P h v3 v5 v0 v4 u406 v7

theorem rup227 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup226 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause63 P h v2 v0 v1 u251 v5 rejected)
  clause71 P h v0 v4 u251 v3 u406 v6

theorem rup228 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup227 P h rejected v1 v2 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause79 P h u252 v4 v0 v3 rejected v6)
  clause67 P h v2 u252 v1 v0 v5 u406

theorem rup229 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = false) (v5 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup227 P h rejected v1 v2 v3 v4 v0 v5)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup228 P h rejected v1 v2 v3 v4 v0 v5)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause66 P h v2 u252 v1 u251 v0 rejected)
  clause77 P h u252 v4 u251 v3 u406 v5

theorem rup230 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause42 P h rejected v3 v0 v4 v6 v7)
  clause24 P h v1 u178 v2 v0 v5 v6

theorem rup231 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => rup230 P h rejected v1 v2 v3 v4 v0 v5 v6)
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause19 P h v1 rejected v2 u179 v0 v5)
  clause48 P h u178 v3 u179 v4 v5 v6

theorem rup232 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = -1) : False :=
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup177 P h rejected v1 v2 v0)
  rup231 P h v0 u142 v2 v3 v4 v5 v6

theorem rup233 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause42 P h v0 v3 rejected v4 v6 v7)
  clause27 P h v1 v0 v2 u179 v5 v6

theorem rup234 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => rup233 P h rejected v1 v0 v2 v3 v4 v5 v6)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause48 P h u178 v2 rejected v3 v5 v6)
  clause32 P h v1 u178 v0 u179 v4 v5

theorem rup235 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 1 7 = -1) : False :=
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup232 P h rejected v1 v0 v2 v3 v4 v5)
  let u142 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup118 P h rejected v1 v0 u395)
  rup234 P h v0 u142 v2 v3 u395 v4 v5

theorem rup236 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 1 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = 1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => clause48 P h rejected v3 v0 v4 v6 v7)
  clause29 P h v1 u178 v2 v0 v5 v6

theorem rup237 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 6 = 1) (v6 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => rup236 P h rejected v0 v1 v2 v3 v4 v5 v6)
  let u178 : P.lt 6 0 1 = true := (boolCases (P.lt 6 0 1)).resolve_right (fun rejected => clause42 P h rejected v2 u179 v3 v5 v6)
  clause34 P h v0 u178 v1 u179 v4 v5

theorem rup238 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 1 = true) (v3 : P.lt 7 1 2 = true) (v4 : P.sgn 1 6 = 1) (v5 : P.sgn 1 7 = -1) : False :=
  let u143 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => rup235 P h rejected v1 v2 v3 v4 v5)
  let u395 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => rup161 P h v0 v1 u143 rejected)
  rup237 P h v0 u143 v2 v3 u395 v4 v5

theorem rup239 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 6 = 1) (v7 : P.sgn 1 7 = -1) : False :=
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause48 P h v0 v3 rejected v4 v6 v7)
  clause26 P h v1 v0 v2 u179 v5 v6

theorem rup240 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 6 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 1 2 = true) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 7 1 2 = true) (v5 : P.sgn 1 5 = -1) (v6 : P.sgn 1 7 = -1) : False :=
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup239 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u179 : P.lt 6 1 2 = false := (boolCases (P.lt 6 1 2)).resolve_left (fun rejected => clause42 P h u178 v3 rejected v4 v0 v6)
  clause21 P h v1 u178 v2 u179 v5 v0

end Thrackle.CensusElevenCompact21
