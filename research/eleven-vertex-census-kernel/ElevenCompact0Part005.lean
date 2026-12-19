import ElevenCompact0Part004

namespace Thrackle.CensusElevenCompact0

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem rup303 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 10 1 2 = true) : False :=
  let u395 : P.sgn 2 10 = 1 := (P.sgn_val 2 10 (by decide)).resolve_right (fun rejected => clause90 P h v0 v1 rejected)
  let u379 : P.sgn 0 10 = 1 := (P.sgn_val 0 10 (by decide)).resolve_right (fun rejected => rup300 P h rejected v0)
  clause115 P h u379 u395

theorem rup304 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 10 0 1 = false) : False :=
  let u317 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => rup303 P h v0 rejected)
  clause5 P h v1 u317 v0

theorem rup305 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.lt 10 0 1 = false) : False :=
  let u395 : P.sgn 2 10 = 1 := (P.sgn_val 2 10 (by decide)).resolve_right (fun rejected => rup272 P h v0 rejected)
  rup281 P h v1 v0 u395

theorem rup306 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) : False :=
  let u318 : P.lt 10 0 2 = false := (boolCases (P.lt 10 0 2)).resolve_left (fun rejected => rup304 P h rejected v0)
  let u379 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => rup298 P h rejected u318)
  rup305 P h u379 v0

theorem rup307 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 2 9 = 1) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 0 9 = 1) : False :=
  let u316 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => rup306 P h rejected)
  let u280 : P.lt 9 0 1 = true := (boolCases (P.lt 9 0 1)).resolve_right (fun rejected => rup302 P h u316 rejected v1 v2)
  let u281 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => clause3 P h u280 rejected v1)
  let u387 : P.sgn 1 9 = 1 := (P.sgn_val 1 9 (by decide)).resolve_right (fun rejected => clause109 P h v2 v0 rejected u280 v1)
  clause110 P h v2 v0 u387 u281 v1

theorem rup308 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 9 11 = 1) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 0 9 = 1) (v3 : P.sgn 2 9 = -1) : False :=
  let u294 : P.lt 9 0 11 = false := (boolCases (P.lt 9 0 11)).resolve_left (fun rejected => clause108 P h v2 v0 rejected v3 v1)
  let u300 : P.lt 9 2 11 = true := (boolCases (P.lt 9 2 11)).resolve_right (fun rejected => clause107 P h v2 v0 u294 v3 v1 rejected)
  let u21 : P.lt 0 9 10 = true := (boolCases (P.lt 0 9 10)).resolve_right (fun rejected => clause112 P h rejected v2 v0 u294)
  let u379 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => clause80 P h u294 v2 rejected u21)
  let u78 : P.lt 2 9 10 = false := (boolCases (P.lt 2 9 10)).resolve_left (fun rejected => clause111 P h u21 rejected v2 v3 v1 v0)
  let u395 : P.sgn 2 10 = 1 := (P.sgn_val 2 10 (by decide)).resolve_right (fun rejected => rup272 P h u379 rejected)
  clause92 P h u300 v3 u395 u78

theorem rup309 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 2 9 = -1) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 0 9 = 1) : False :=
  let u422 : P.sgn 9 11 = 1 := (P.sgn_val 9 11 (by decide)).resolve_right (fun rejected => clause106 P h v2 rejected v0 v1)
  rup308 P h u422 v1 v2 v0

theorem rup310 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 0 9 = 1) : False :=
  let u394 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup307 P h rejected v0 v1)
  rup309 P h u394 v0 v1

theorem rup311 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 9 = 1) : False :=
  let u316 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => rup306 P h rejected)
  let u379 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => rup298 P h rejected v0)
  clause77 P h v1 u316 v2 v0 v3 u379

theorem rup312 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 9 = 1) : False :=
  let u316 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => rup306 P h rejected)
  let u379 : P.sgn 0 10 = 1 := (P.sgn_val 0 10 (by decide)).resolve_right (fun rejected => rup300 P h rejected v0)
  clause78 P h v1 u316 v2 v0 v3 u379

theorem rup313 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 9 0 2 = true) (v2 : P.sgn 0 9 = 1) : False :=
  let u318 : P.lt 10 0 2 = true := (boolCases (P.lt 10 0 2)).resolve_right (fun rejected => rup311 P h rejected v0 v1 v2)
  rup312 P h u318 v0 v1 v2

theorem rup318 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 8 = -1) : False :=
  let u378 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => rup310 P h v0 rejected)
  clause67 P h v1 v3 v2 v0 v4 u378

theorem rup319 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 9 = -1) : False :=
  let u316 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => rup306 P h rejected)
  let u379 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => rup298 P h rejected v0)
  clause73 P h v1 u316 v2 v0 v3 u379

theorem rup320 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = true) (v3 : P.sgn 0 9 = -1) : False :=
  let u316 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => rup306 P h rejected)
  let u379 : P.sgn 0 10 = 1 := (P.sgn_val 0 10 (by decide)).resolve_right (fun rejected => rup300 P h rejected v0)
  clause74 P h v1 u316 v2 v0 v3 u379

theorem rup321 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = true) : False :=
  let u318 : P.lt 10 0 2 = true := (boolCases (P.lt 10 0 2)).resolve_right (fun rejected => rup319 P h rejected v1 v2 v0)
  rup320 P h u318 v1 v2 v0

theorem rup322 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = false) (v4 : P.sgn 0 8 = -1) : False :=
  let u378 : P.sgn 0 9 = 1 := (P.sgn_val 0 9 (by decide)).resolve_right (fun rejected => rup321 P h rejected v3 v0)
  clause68 P h v1 v3 v2 v0 v4 u378

theorem rup323 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 1 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = -1) : False :=
  let u282 : P.lt 9 0 2 = false := (boolCases (P.lt 9 0 2)).resolve_left (fun rejected => rup322 P h rejected v1 v2 v0 v3)
  rup318 P h u282 v1 v2 v0 v3

theorem rup324 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = -1) : False :=
  let u316 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => rup306 P h rejected)
  let u379 : P.sgn 0 10 = 1 := (P.sgn_val 0 10 (by decide)).resolve_right (fun rejected => rup300 P h rejected v0)
  clause76 P h v1 u316 v2 v0 v3 u379

theorem rup325 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = -1) : False :=
  let u316 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => rup306 P h rejected)
  let u379 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => rup298 P h rejected v0)
  clause75 P h v1 u316 v2 v0 v3 u379

theorem rup326 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.lt 9 0 1 = true) (v2 : P.lt 9 0 2 = false) : False :=
  let u318 : P.lt 10 0 2 = true := (boolCases (P.lt 10 0 2)).resolve_right (fun rejected => rup325 P h rejected v1 v2 v0)
  rup324 P h u318 v1 v2 v0

theorem rup327 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 1 = true) (v4 : P.sgn 0 8 = -1) : False :=
  let u282 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup326 P h v0 v3 rejected)
  clause70 P h v1 v3 v2 u282 v4 v0

theorem rup328 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.lt 9 0 1 = true) : False :=
  let u282 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup310 P h rejected v0)
  rup313 P h v1 u282 v0

theorem rup330 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 8 0 2 = true) (v2 : P.sgn 0 8 = -1) : False :=
  let u280 : P.lt 9 0 1 = true := (boolCases (P.lt 9 0 1)).resolve_right (fun rejected => rup323 P h rejected v0 v1 v2)
  let u378 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => rup328 P h rejected u280)
  rup327 P h u378 v0 v1 u280 v2

theorem rup331 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 2 5 = 1) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 5 = -1) : False :=
  let u396 : P.sgn 3 5 = -1 := (P.sgn_val 3 5 (by decide)).resolve_left (fun rejected => clause102 P h v3 rejected v0 v1)
  let u140 : P.lt 5 0 3 = true := (boolCases (P.lt 5 0 3)).resolve_right (fun rejected => clause100 P h v3 u396 rejected v0 v1)
  let u1 : P.lt 0 4 5 = true := (boolCases (P.lt 0 4 5)).resolve_right (fun rejected => clause79 P h u140 v2 v3 rejected)
  clause105 P h u1 v3 u396 u140

theorem rup332 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.lt 5 0 2 = true) (v4 : P.sgn 0 4 = -1) : False :=
  let u137 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => clause2 P h v0 rejected v3)
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => clause8 P h v1 v0 v2 v3 v4 rejected)
  let u390 : P.sgn 2 5 = -1 := (P.sgn_val 2 5 (by decide)).resolve_left (fun rejected => rup331 P h rejected v3 v4 u374)
  let u383 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => clause103 P h u374 u390 rejected u137 v3)
  clause104 P h u374 u390 u383 v0 v3

theorem rup333 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 0 4 = -1) (v3 : P.sgn 0 8 = -1) : False :=
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup330 P h rejected v0 v3)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v2)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup205 P h rejected v1 u244 v0 v2 v3)
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup332 P h u136 v1 u102 rejected v2)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => clause7 P h v1 u136 u102 u138 v2 rejected)
  rup194 P h u136 u138 u244 v0 u374 v3

theorem rup335 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 1 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u378 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => rup328 P h rejected v0)
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup186 P h v5 v1 rejected v2 v4 v6)
  clause63 P h u244 v0 v2 v3 v6 u378

theorem rup336 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = -1) : False :=
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup186 P h v4 v1 rejected v2 v3 v5)
  let u280 : P.lt 9 0 1 = false := (boolCases (P.lt 9 0 1)).resolve_left (fun rejected => rup335 P h rejected v1 v2 v0 v3 v4 v5)
  let u378 : P.sgn 0 9 = 1 := (P.sgn_val 0 9 (by decide)).resolve_right (fun rejected => rup321 P h rejected u280 v0)
  clause60 P h u244 u280 v2 v0 v5 u378

theorem rup338 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = -1) : False :=
  let u378 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => rup310 P h v0 rejected)
  let u280 : P.lt 9 0 1 = false := (boolCases (P.lt 9 0 1)).resolve_left (fun rejected => rup326 P h u378 rejected v0)
  clause59 P h v1 u280 v2 v0 v3 u378

theorem rup339 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 8 = -1) : False :=
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup186 P h v0 v1 rejected v2 v3 v4)
  let u282 : P.lt 9 0 2 = false := (boolCases (P.lt 9 0 2)).resolve_left (fun rejected => rup336 P h rejected v1 v2 v3 v0 v4)
  rup338 P h u282 u244 v2 v4

theorem rup340 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 4 0 2 = false) (v3 : P.sgn 0 4 = -1) (v4 : P.sgn 0 5 = -1) : False :=
  let u136 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup332 P h rejected v1 v2 v0 v3)
  clause12 P h v1 u136 v2 v0 v3 v4

theorem rup342 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 5 0 1 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 9 0 2 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 8 = -1) : False :=
  let u280 : P.lt 9 0 1 = false := (boolCases (P.lt 9 0 1)).resolve_left (fun rejected => rup328 P h v0 rejected)
  let u246 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup333 P h rejected v1 v5 v6)
  clause60 P h v3 u280 u246 v4 v6 v0

theorem rup343 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 8 = -1) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 0 4 = -1) : False :=
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v2)
  let u246 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup333 P h rejected v1 v2 v0)
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => rup339 P h rejected v1 u246 v2 v0)
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup340 P h rejected v1 u102 v2 u374)
  let u136 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => clause7 P h v1 rejected u102 u138 v2 u374)
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup143 P h u374 u136 u138 rejected u246 v0)
  let u282 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup338 P h rejected u244 u246 v0)
  let u378 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => rup342 P h rejected v1 u136 u244 u282 v2 v0)
  let u280 : P.lt 9 0 1 = false := (boolCases (P.lt 9 0 1)).resolve_left (fun rejected => clause63 P h u244 rejected u246 u282 v0 u378)
  rup321 P h u378 u280 u282

theorem rup344 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 4 = -1) : False :=
  let u377 : P.sgn 0 8 = 1 := (P.sgn_val 0 8 (by decide)).resolve_right (fun rejected => rup343 P h rejected v1 v4)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v4)
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => rup291 P h v2 u102 v0 v3 v4 rejected u377)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup236 P h v3 rejected v2 v0 u374 u377)
  clause7 P h v1 u136 u102 v2 v4 u374

theorem rup347 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = -1) : False :=
  let u280 : P.lt 9 0 1 = true := (boolCases (P.lt 9 0 1)).resolve_right (fun rejected => rup321 P h v4 rejected v0)
  clause69 P h v1 u280 v2 v0 v3 v4

theorem rup348 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = -1) : False :=
  let u280 : P.lt 9 0 1 = false := (boolCases (P.lt 9 0 1)).resolve_left (fun rejected => rup326 P h v4 rejected v0)
  clause65 P h v1 u280 v2 v0 v3 v4

theorem rup349 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) : False :=
  let u282 : P.lt 9 0 2 = false := (boolCases (P.lt 9 0 2)).resolve_left (fun rejected => rup347 P h rejected v1 v2 v3 v0)
  rup348 P h u282 v1 v2 v3 v0

theorem rup350 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) : False :=
  let u280 : P.lt 9 0 1 = false := (boolCases (P.lt 9 0 1)).resolve_left (fun rejected => rup313 P h rejected v3 v0)
  clause66 P h v1 u280 v2 v3 v4 v0

theorem rup351 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.lt 8 0 1 = true) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = 1) : False :=
  let u282 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup310 P h rejected v0)
  rup350 P h v0 v1 v2 u282 v3

theorem rup352 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 8 0 1 = true) (v2 : P.sgn 0 8 = 1) : False :=
  let u378 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => rup351 P h rejected v1 v0 v2)
  rup349 P h u378 v1 v0 v2

theorem rup353 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = -1) : False :=
  let u377 : P.sgn 0 8 = 1 := (P.sgn_val 0 8 (by decide)).resolve_right (fun rejected => rup343 P h rejected v1 v3)
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup352 P h v0 rejected u377)
  rup344 P h u244 v1 v2 v0 v3

theorem rup354 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.sgn 0 4 = -1) : False :=
  let u377 : P.sgn 0 8 = 1 := (P.sgn_val 0 8 (by decide)).resolve_right (fun rejected => rup343 P h rejected v1 v4)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v4)
  let u246 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup353 P h rejected v1 v2 v4)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => rup241 P h rejected v0 v2 v3 u246 u377)
  clause11 P h v1 v0 u102 v2 v4 u374

theorem rup355 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.sgn 0 4 = -1) : False :=
  let u246 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup353 P h rejected v1 v2 v3)
  let u377 : P.sgn 0 8 = 1 := (P.sgn_val 0 8 (by decide)).resolve_right (fun rejected => rup343 P h rejected v1 v3)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v3)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup354 P h rejected v1 v2 v0 v3)
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => rup219 P h v2 u136 v0 u246 rejected u377)
  clause7 P h v1 u136 u102 v2 v3 u374

theorem rup357 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = -1) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) : False :=
  let u280 : P.lt 9 0 1 = true := (boolCases (P.lt 9 0 1)).resolve_right (fun rejected => rup321 P h v0 rejected v3)
  clause64 P h v1 u280 v2 v3 v4 v0

theorem rup359 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = 1) (v4 : P.sgn 0 9 = -1) : False :=
  let u280 : P.lt 9 0 1 = false := (boolCases (P.lt 9 0 1)).resolve_left (fun rejected => rup326 P h v4 rejected v0)
  clause61 P h v1 u280 v2 v0 v3 v4

theorem rup360 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = 1) : False :=
  let u378 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => rup310 P h v0 rejected)
  rup359 P h v0 v1 v2 v3 u378

theorem rup361 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = 1) : False :=
  let u280 : P.lt 9 0 1 = true := (boolCases (P.lt 9 0 1)).resolve_right (fun rejected => clause62 P h v1 rejected v2 v3 v4 v0)
  rup328 P h v0 u280

theorem rup362 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = true) (v3 : P.sgn 0 8 = 1) : False :=
  let u378 : P.sgn 0 9 = 1 := (P.sgn_val 0 9 (by decide)).resolve_right (fun rejected => rup357 P h rejected v1 v2 v0 v3)
  rup361 P h u378 v1 v2 v0 v3

theorem rup363 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.sgn 0 8 = 1) : False :=
  let u282 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup360 P h rejected v1 v0 v2)
  rup362 P h u282 v1 v0 v2

theorem rup364 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.sgn 0 4 = -1) : False :=
  let u246 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup353 P h rejected v1 v0 v2)
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup355 P h rejected v1 v0 v2)
  let u377 : P.sgn 0 8 = 1 := (P.sgn_val 0 8 (by decide)).resolve_right (fun rejected => rup343 P h rejected v1 v2)
  rup363 P h u246 u244 u377

theorem rup365 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 8 = 1) : False :=
  let u246 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup363 P h rejected v0 v4)
  rup230 P h v1 v2 v0 u246 v3 v4

theorem rup367 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = 1) (v3 : P.sgn 0 8 = 1) : False :=
  let u244 : P.lt 8 0 1 = true := (boolCases (P.lt 8 0 1)).resolve_right (fun rejected => rup365 P h rejected v0 v1 v2 v3)
  let u246 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup352 P h rejected u244 v3)
  rup225 P h u246 v0 v1 u244 v2 v3

theorem rup368 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = false) (v1 : P.sgn 0 4 = -1) : False :=
  let u138 : P.lt 5 0 2 = true := (boolCases (P.lt 5 0 2)).resolve_right (fun rejected => rup364 P h rejected v0 v1)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v0 rejected v1)
  let u377 : P.sgn 0 8 = 1 := (P.sgn_val 0 8 (by decide)).resolve_right (fun rejected => rup343 P h rejected v0 v1)
  let u136 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup332 P h rejected v0 u102 u138 v1)
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => rup367 P h u136 u138 rejected u377)
  rup340 P h u138 v0 u102 v1 u374

theorem rup369 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 4 = -1) : False :=
  let u380 : P.sgn 1 3 = 1 := (P.sgn_val 1 3 (by decide)).resolve_right (fun rejected => clause81 P h rejected)
  let u100 : P.lt 4 0 1 = true := (boolCases (P.lt 4 0 1)).resolve_right (fun rejected => rup368 P h rejected v0)
  let u382 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause83 P h u100 u380 rejected)
  let u22 : P.lt 1 3 4 = false := (boolCases (P.lt 1 3 4)).resolve_left (fun rejected => clause84 P h u100 u380 u382 rejected)
  let u389 : P.sgn 2 4 = 1 := (P.sgn_val 2 4 (by decide)).resolve_right (fun rejected => clause98 P h u22 rejected u382)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => rup276 P h u100 rejected)
  clause93 P h v0 u389 u102

theorem rup372 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.sgn 1 4 = 1) : False :=
  let u380 : P.sgn 1 3 = 1 := (P.sgn_val 1 3 (by decide)).resolve_right (fun rejected => clause81 P h rejected)
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u22 : P.lt 1 3 4 = false := (boolCases (P.lt 1 3 4)).resolve_left (fun rejected => clause84 P h v0 u380 v1 rejected)
  clause98 P h u22 u389 v1

theorem rup373 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) : False :=
  let u380 : P.sgn 1 3 = 1 := (P.sgn_val 1 3 (by decide)).resolve_right (fun rejected => clause81 P h rejected)
  let u382 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause83 P h v0 u380 rejected)
  rup372 P h v0 u382

theorem rup378 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 2 5 = -1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = true) : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause94 P h u373 u389 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup373 P h rejected)
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => clause10 P h u100 v1 u102 v2 u373 rejected)
  let u137 : P.lt 5 1 2 = true := (boolCases (P.lt 5 1 2)).resolve_right (fun rejected => clause2 P h v1 rejected v2)
  let u383 : P.sgn 1 5 = 1 := (P.sgn_val 1 5 (by decide)).resolve_right (fun rejected => clause103 P h u374 v0 rejected u137 v2)
  clause104 P h u374 v0 u383 v1 v2

theorem rup379 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = 1) (v4 : P.sgn 3 5 = -1) : False :=
  let u140 : P.lt 5 0 3 = true := (boolCases (P.lt 5 0 3)).resolve_right (fun rejected => clause100 P h v2 v4 rejected v3 v1)
  clause101 P h v2 v4 u140 v3 v1 v0

theorem rup380 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 2 3 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 0 5 = -1) (v3 : P.sgn 2 5 = 1) : False :=
  let u396 : P.sgn 3 5 = 1 := (P.sgn_val 3 5 (by decide)).resolve_right (fun rejected => rup379 P h v0 v1 v2 v3 rejected)
  clause102 P h v2 u396 v3 v1

theorem rup381 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.lt 5 0 2 = true) (v2 : P.sgn 2 5 = 1) : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u151 : P.lt 5 2 3 = true := (boolCases (P.lt 5 2 3)).resolve_right (fun rejected => clause91 P h rejected u389 v2)
  rup380 P h u151 v1 v0 v2

end Thrackle.CensusElevenCompact0
