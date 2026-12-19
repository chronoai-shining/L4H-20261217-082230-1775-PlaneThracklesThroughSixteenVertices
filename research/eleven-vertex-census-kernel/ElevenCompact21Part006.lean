import ElevenCompact21Part005

namespace Thrackle.CensusElevenCompact21

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem rup303 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 9 = 1) : False :=
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup297 P h rejected v1 v0 v2 v3 v4 v5)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup302 P h u405 v0 rejected v2 v3 v5)
  rup298 P h u216 v1 v0 v4 u405

theorem rup304 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 9 1 2 = true) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause60 P h v2 rejected v1 v3 v6 v0)
  clause81 P h u252 v5 v3 v4 v0 v7

theorem rup305 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup304 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause64 P h v2 rejected v1 v0 v5 u406)
  clause73 P h u252 v4 v0 v3 u406 v6

theorem rup306 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup305 P h rejected v1 v2 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => clause65 P h v2 v0 v1 u251 v5 rejected)
  clause83 P h v0 v4 u251 v3 u406 v6

theorem rup307 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup306 P h rejected v1 v2 v3 v4 v0 v5)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup305 P h rejected v1 v2 v3 v4 v0 v5)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause61 P h v2 u252 v1 u251 v0 rejected)
  clause75 P h u252 v4 u251 v3 u406 v5

theorem rup308 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 9 = 1) : False :=
  let u215 : P.lt 7 1 2 = false := (boolCases (P.lt 7 1 2)).resolve_left (fun rejected => rup303 P h rejected v1 v2 v3 v4 v5)
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause2 P h rejected u215 v0)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup307 P h rejected u215 v0 v2 v3 v5)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause103 P h v4 rejected u214 u405 v0 u215)
  rup265 P h u214 v1 u215 u397

theorem rup309 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 8 = 1) (v7 : P.sgn 2 9 = 1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause53 P h v2 v0 v1 rejected v5 v6)
  clause73 P h v0 v4 u251 v3 v6 v7

theorem rup310 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup309 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => clause56 P h v2 u252 v1 rejected v5 v0)
  clause83 P h u252 v4 u251 v3 v0 v6

theorem rup311 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = true) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup310 P h rejected v1 v2 v3 v4 v5 v6)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause52 P h v2 rejected v1 v0 v5 u406)
  clause81 P h u252 v4 v0 v3 u406 v6

theorem rup312 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = -1) (v5 : P.sgn 2 9 = 1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup310 P h rejected v1 v2 v0 v3 v4 v5)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup311 P h rejected v1 v2 v0 v3 v4 v5)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause57 P h v2 rejected v1 u251 v4 u406)
  clause75 P h u252 v3 u251 v0 u406 v5

theorem rup313 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = true) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 9 = 1) : False :=
  let u215 : P.lt 7 1 2 = false := (boolCases (P.lt 7 1 2)).resolve_left (fun rejected => rup303 P h rejected v1 v0 v2 v3 v4)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup308 P h rejected v1 v0 v2 v3 v4)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup196 P h rejected v1 u215 u216 v3)
  rup312 P h v0 u215 u216 v2 u405 v4

theorem rup315 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => clause74 P h v3 v5 v0 v4 rejected v7)
  clause53 P h v2 v3 v1 v0 v6 u406

theorem rup316 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup315 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause72 P h v0 v4 u251 v3 rejected v6)
  clause52 P h v2 v0 v1 u251 v5 u406

theorem rup317 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup316 P h rejected v1 v2 v3 v4 v5 v6)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause82 P h u252 v4 rejected v3 v0 v6)
  clause56 P h v2 u252 v1 u251 v5 v0

theorem rup318 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup316 P h rejected v1 v2 v3 v4 v0 v5)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup317 P h rejected v1 v2 v3 v4 v0 v5)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause57 P h v2 u252 v1 rejected v0 u406)
  clause80 P h u252 v4 u251 v3 u406 v5

theorem rup319 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup318 P h rejected v0 v2 v3 v4 v6)
  rup196 P h u405 v1 v0 v2 v5

theorem rup320 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = -1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 8 1 2 = false) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 7 = 1) (v7 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause80 P h rejected v5 v3 v4 v0 v7)
  clause54 P h v2 u252 v1 v3 v6 v0

theorem rup321 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup320 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause72 P h rejected v4 v0 v3 u406 v6)
  clause58 P h v2 u252 v1 v0 v5 u406

theorem rup322 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = false) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup321 P h rejected v1 v2 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => clause74 P h v0 v4 u251 v3 rejected v6)
  clause55 P h v2 v0 v1 u251 v5 u406

theorem rup323 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 7 0 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup322 P h rejected v0 v1 v2 v3 v4 v5)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup321 P h rejected v0 v1 v2 v3 v4 v5)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause82 P h u252 v3 u251 v2 rejected v5)
  clause59 P h v1 u252 v0 u251 v4 u406

theorem rup324 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 9 = -1) : False :=
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup319 P h rejected v1 v0 v2 v3 v4 v5)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup298 P h v0 v1 u215 v4 rejected)
  rup323 P h u215 v0 v2 v3 u405 v5

theorem rup325 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 8 = -1) (v7 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => clause80 P h v0 v4 rejected v3 v6 v7)
  clause65 P h v2 v0 v1 u251 v5 v6

theorem rup326 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup325 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause74 P h u252 v4 rejected v3 v0 v6)
  clause60 P h v2 u252 v1 u251 v5 v0

theorem rup327 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = 1) (v6 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup326 P h rejected v1 v2 v3 v4 v5 v6)
  let u252 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => clause82 P h rejected v4 v0 v3 u406 v6)
  clause61 P h v2 u252 v1 v0 v5 u406

theorem rup328 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 7 0 2 = true) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 2 7 = 1) (v5 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => rup327 P h rejected v0 v1 v2 v3 v4 v5)
  let u406 : P.sgn 2 8 = 1 := (P.sgn_val 2 8 (by decide)).resolve_right (fun rejected => rup326 P h rejected v0 v1 v2 v3 v4 v5)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => clause72 P h rejected v3 u251 v2 u406 v5)
  clause64 P h v1 u252 v0 u251 v4 u406

theorem rup329 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) (v5 : P.sgn 2 9 = -1) : False :=
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup324 P h rejected v1 v2 v3 v4 v5)
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup328 P h rejected u216 v2 v3 v0 v5)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => clause108 P h v4 v0 rejected u215 u216)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup253 P h rejected v1 u215 u397)
  clause106 P h v4 v0 u397 u214 u216

theorem rup330 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = -1) (v4 : P.sgn 2 7 = -1) : False :=
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause2 P h rejected v0 v2)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => rup273 P h v2 v0 v3 rejected v4)
  rup265 P h u214 v1 v0 u397

theorem rup331 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 1 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.lt 9 1 2 = false) (v5 : P.lt 9 0 2 = true) (v6 : P.sgn 2 7 = -1) (v7 : P.sgn 2 9 = -1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause72 P h v3 v5 v0 v4 rejected v7)
  clause62 P h v2 v3 v1 v0 v6 u406

theorem rup332 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => rup331 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => clause63 P h v2 v0 v1 u251 v5 rejected)
  clause74 P h v0 v4 u251 v3 u406 v6

theorem rup333 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 8 = 1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) (v6 : P.sgn 2 9 = -1) : False :=
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup332 P h rejected v1 v2 v3 v4 v5 v6)
  let u251 : P.lt 8 1 2 = true := (boolCases (P.lt 8 1 2)).resolve_right (fun rejected => clause66 P h v2 u252 v1 rejected v5 v0)
  clause82 P h u252 v4 u251 v3 v0 v6

theorem rup334 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 9 = -1) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.lt 9 1 2 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 2 7 = -1) : False :=
  let u406 : P.sgn 2 8 = -1 := (P.sgn_val 2 8 (by decide)).resolve_left (fun rejected => rup333 P h rejected v1 v2 v3 v4 v5 v0)
  let u252 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup332 P h rejected v1 v2 v3 v4 v5 v0)
  let u251 : P.lt 8 1 2 = false := (boolCases (P.lt 8 1 2)).resolve_left (fun rejected => clause67 P h v2 u252 v1 rejected v5 u406)
  clause80 P h u252 v4 u251 v3 u406 v0

theorem rup335 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 9 = -1) (v1 : P.lt 4 1 2 = false) (v2 : P.lt 9 1 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 7 = -1) : False :=
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup329 P h rejected v1 v2 v3 v4 v0)
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup324 P h rejected v1 v2 v3 v4 v0)
  let u215 : P.lt 7 1 2 = false := (boolCases (P.lt 7 1 2)).resolve_left (fun rejected => rup334 P h v0 rejected u216 v2 v3 u405)
  rup330 P h u215 v1 u216 v4 u405

theorem rup341 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 4 = -1) (v1 : P.lt 4 1 2 = true) : False :=
  let u401 : P.sgn 2 3 = -1 := (P.sgn_val 2 3 (by decide)).resolve_left (fun rejected => clause51 P h rejected)
  let u50 : P.lt 2 3 4 = false := (boolCases (P.lt 2 3 4)).resolve_left (fun rejected => clause94 P h v1 u401 v0 rejected)
  let u108 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause93 P h rejected u401 v0 u50)
  let u386 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => clause98 P h u50 rejected v0)
  let u106 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => clause0 P h rejected v1 u108)
  clause6 P h u106 u108 u386

theorem rup342 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 4 1 2 = true) : False :=
  let u401 : P.sgn 2 3 = -1 := (P.sgn_val 2 3 (by decide)).resolve_left (fun rejected => clause51 P h rejected)
  let u402 : P.sgn 2 4 = 1 := (P.sgn_val 2 4 (by decide)).resolve_right (fun rejected => rup341 P h rejected v0)
  clause95 P h v0 u401 u402

theorem rup343 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 2 7 = -1) (v4 : P.sgn 2 9 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup266 P h v4 u107 v1 v2 rejected)
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup144 P h v3 rejected v0 v1 v2 v4)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause1 P h rejected u215 v0)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup224 P h rejected u107 u214 u215)
  clause100 P h u389 u397 u214 v3 v0

theorem rup344 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 2 9 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup266 P h v3 u107 v1 v2 rejected)
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup343 P h rejected v1 v2 v0 v3)
  let u215 : P.lt 7 1 2 = false := (boolCases (P.lt 7 1 2)).resolve_left (fun rejected => rup229 P h v0 rejected u216 v1 v2 v3)
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause2 P h rejected u215 u216)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup265 P h u214 u107 u215 rejected)
  clause101 P h u389 u397 u214 v0 u216

theorem rup345 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 7 = -1) : False :=
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup191 P h v2 v0 v1 v3 v4 rejected v5)
  rup173 P h v1 v0 v2 v3 v4 u396 v5

theorem rup346 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = 1) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 7 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup345 P h rejected v1 v2 v3 v0 v4)
  rup171 P h u142 u107 v1 v0

theorem rup347 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 1 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = -1) : False :=
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup158 P h v0 v1 v2 v3 v4 rejected v5)
  rup164 P h v5 v0 v1 v2 v3 v4 u396

theorem rup349 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = true) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 1 7 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup346 P h rejected v0 v1 v2 v3)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup161 P h rejected u107 v0 u395)
  rup347 P h u142 v0 v1 v2 u395 v3

theorem rup350 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = -1) (v5 : P.sgn 1 7 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u396 : P.sgn 1 6 = -1 := (P.sgn_val 1 6 (by decide)).resolve_left (fun rejected => rup146 P h v5 v0 v1 v2 v3 v4 rejected)
  let u178 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup149 P h rejected u107 v1 v2 v3 v4 u396 v5)
  let u179 : P.lt 6 1 2 = true := (boolCases (P.lt 6 1 2)).resolve_right (fun rejected => clause35 P h u178 v2 rejected v3 u396 v5)
  clause28 P h v0 u178 v1 u179 v4 u396

theorem rup351 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 5 = -1) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 7 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup350 P h rejected v1 v2 v3 v0 v4)
  rup118 P h u142 u107 v1 v0

theorem rup352 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 1 2 = false) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 1 2 = false) (v4 : P.sgn 1 5 = 1) (v5 : P.sgn 1 7 = -1) : False :=
  let u396 : P.sgn 1 6 = 1 := (P.sgn_val 1 6 (by decide)).resolve_right (fun rejected => rup187 P h v1 v0 v2 v3 v4 rejected v5)
  rup179 P h v2 v0 v1 v3 v4 u396 v5

theorem rup353 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 1 5 = 1) (v4 : P.sgn 1 7 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u142 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup177 P h rejected u107 v0 v3)
  rup352 P h u142 v0 v1 v2 v3 v4

theorem rup354 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 5 1 2 = false) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = false) (v3 : P.sgn 1 7 = -1) : False :=
  let u395 : P.sgn 1 5 = -1 := (P.sgn_val 1 5 (by decide)).resolve_left (fun rejected => rup353 P h v0 v1 v2 rejected v3)
  rup351 P h u395 v0 v1 v2 v3

theorem rup355 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = -1) (v1 : P.lt 7 0 1 = false) (v2 : P.lt 7 1 2 = false) : False :=
  let u143 : P.lt 5 1 2 = false := (boolCases (P.lt 5 1 2)).resolve_left (fun rejected => rup349 P h rejected v1 v2 v0)
  rup354 P h u143 v1 v2 v0

theorem rup356 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = -1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 7 = 1) : False :=
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup355 P h v0 rejected v1)
  clause105 P h v3 v0 u214 v4 v2

theorem rup357 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 1 7 = 1) (v1 : P.lt 7 1 2 = false) (v2 : P.lt 7 0 2 = false) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 7 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup265 P h rejected u107 v1 v0)
  clause109 P h v3 v4 v2 v0 u214 v1

theorem rup358 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False :=
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup357 P h rejected v1 v0 v2 v3)
  rup356 P h u397 v1 v0 v2 v3

theorem rup359 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 2 9 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup266 P h v3 u107 v1 v2 rejected)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup344 P h rejected v1 v2 v3)
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup358 P h rejected v0 u389 u405)
  rup258 P h u405 v0 u216 v1 v2 v3

theorem rup361 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.lt 7 0 2 = true) (v3 : P.sgn 0 7 = 1) (v4 : P.sgn 2 7 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => rup253 P h v0 u107 v1 rejected)
  clause110 P h v3 v4 v2 u397 v0 v1

theorem rup362 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 1 2 = true) (v2 : P.sgn 0 7 = 1) (v3 : P.sgn 2 7 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup361 P h rejected v1 v0 v2 v3)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup224 P h rejected u107 u214 v1)
  clause104 P h v2 u397 u214 v3 v0

theorem rup363 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 2 9 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup266 P h v2 u107 v0 v1 rejected)
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup359 P h rejected v0 v1 v2)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup344 P h rejected v0 v1 v2)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup362 P h rejected u215 u389 u405)
  rup203 P h u405 u215 u216 v0 v1 v2

theorem rup364 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 1 2 = false) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 2 = false) (v4 : P.sgn 2 9 = -1) : False :=
  let u408 : P.sgn 2 10 = -1 := (P.sgn_val 2 10 (by decide)).resolve_left (fun rejected => clause91 P h v3 v0 rejected)
  clause84 P h v2 v3 v1 v0 v4 u408

theorem rup365 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.lt 10 0 2 = false) : False :=
  let u408 : P.sgn 2 10 = -1 := (P.sgn_val 2 10 (by decide)).resolve_left (fun rejected => clause115 P h v0 rejected v1)
  clause114 P h v0 u408

theorem rup366 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.lt 10 0 2 = false) : False :=
  let u392 : P.sgn 0 10 = 1 := (P.sgn_val 0 10 (by decide)).resolve_right (fun rejected => clause8 P h v0 v1 rejected)
  rup365 P h u392 v1

theorem rup367 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 1 2 = true) (v1 : P.lt 10 0 2 = false) : False :=
  let u322 : P.lt 10 0 1 = false := (boolCases (P.lt 10 0 1)).resolve_left (fun rejected => clause4 P h rejected v0 v1)
  rup366 P h u322 v1

theorem rup368 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.lt 9 1 2 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 2 9 = -1) : False :=
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => rup367 P h rejected v0)
  rup364 P h u323 v1 v2 v0 v3

theorem rup370 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 10 = -1) (v1 : P.lt 10 0 2 = true) : False :=
  let u392 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => clause114 P h rejected v0)
  clause113 P h u392 v0 v1

theorem rup372 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 2 9 = -1) : False :=
  let u324 : P.lt 10 0 2 = true := (boolCases (P.lt 10 0 2)).resolve_right (fun rejected => rup368 P h rejected v0 v1 v2)
  let u408 : P.sgn 2 10 = 1 := (P.sgn_val 2 10 (by decide)).resolve_right (fun rejected => rup370 P h rejected u324)
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => clause92 P h u324 rejected u408)
  clause86 P h v1 u324 v0 u323 v2 u408

end Thrackle.CensusElevenCompact21
