import ElevenCompact0Part005

namespace Thrackle.CensusElevenCompact0

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem rup382 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = true) : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause94 P h u373 u389 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup373 P h rejected)
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => clause10 P h u100 v0 u102 v1 u373 rejected)
  let u390 : P.sgn 2 5 = 1 := (P.sgn_val 2 5 (by decide)).resolve_right (fun rejected => rup378 P h rejected v0 v1)
  rup381 P h u374 v1 u390

theorem rup383 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 8 = -1) : False :=
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup330 P h rejected v0 v4)
  rup204 P h v3 v1 v2 u244 v0 v4

theorem rup384 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 9 = 1) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.lt 9 0 2 = true) (v4 : P.sgn 0 8 = -1) : False :=
  let u280 : P.lt 9 0 1 = true := (boolCases (P.lt 9 0 1)).resolve_right (fun rejected => clause60 P h v1 rejected v2 v3 v4 v0)
  rup328 P h v0 u280

theorem rup385 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 9 0 2 = true) (v1 : P.lt 8 0 1 = false) (v2 : P.lt 8 0 2 = false) (v3 : P.sgn 0 8 = -1) : False :=
  let u378 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => rup384 P h rejected v1 v2 v0 v3)
  let u280 : P.lt 9 0 1 = false := (boolCases (P.lt 9 0 1)).resolve_left (fun rejected => clause63 P h v1 rejected v2 v0 v3 u378)
  rup321 P h u378 u280 v0

theorem rup386 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 8 0 2 = false) (v2 : P.sgn 0 8 = -1) : False :=
  let u282 : P.lt 9 0 2 = false := (boolCases (P.lt 9 0 2)).resolve_left (fun rejected => rup385 P h rejected v0 v1 v2)
  rup338 P h u282 v0 v1 v2

theorem rup387 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 5 = 1) (v4 : P.sgn 0 8 = -1) : False :=
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup185 P h v1 v2 rejected v0 v3 v4)
  rup386 P h u244 v0 v4

theorem rup388 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.sgn 0 8 = -1) : False :=
  let u246 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup387 P h rejected v1 v2 v0 v3)
  rup383 P h u246 v1 v2 v0 v3

theorem rup389 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) : False :=
  let u377 : P.sgn 0 8 = -1 := (P.sgn_val 0 8 (by decide)).resolve_left (fun rejected => rup367 P h v1 v2 v0 rejected)
  rup388 P h v0 v1 v2 u377

theorem rup390 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause94 P h u373 u389 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup373 P h rejected)
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => rup389 P h rejected v0 v1)
  clause14 P h u100 v0 u102 v1 u373 u374

theorem rup391 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 2 = true) : False :=
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup390 P h rejected v0)
  rup382 P h u136 v0

theorem rup392 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 8 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.sgn 0 5 = -1) : False :=
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u246 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup386 P h v2 rejected v0)
  rup199 P h v3 v1 u138 v2 u246 v0

theorem rup393 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.sgn 0 5 = -1) : False :=
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u246 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup363 P h rejected v2 v0)
  rup236 P h u246 v1 u138 v2 v3 v0

theorem rup394 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.sgn 0 5 = -1) : False :=
  let u377 : P.sgn 0 8 = -1 := (P.sgn_val 0 8 (by decide)).resolve_left (fun rejected => rup393 P h rejected v1 v0 v2)
  rup392 P h u377 v1 v0 v2

theorem rup395 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 8 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.sgn 0 5 = -1) : False :=
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u246 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup352 P h rejected v2 v0)
  rup241 P h v3 v1 u138 v2 u246 v0

theorem rup396 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 8 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.sgn 0 5 = -1) : False :=
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u246 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup330 P h v2 rejected v0)
  rup143 P h v3 v1 u138 v2 u246 v0

theorem rup397 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.sgn 0 5 = -1) : False :=
  let u377 : P.sgn 0 8 = -1 := (P.sgn_val 0 8 (by decide)).resolve_left (fun rejected => rup395 P h rejected v1 v0 v2)
  rup396 P h u377 v1 v0 v2

theorem rup398 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.lt 5 0 1 = true) : False :=
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup397 P h rejected v1 v0)
  rup394 P h u244 v1 v0

theorem rup399 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause94 P h u373 u389 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup373 P h rejected)
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => rup398 P h rejected v0)
  clause13 P h u100 v0 u102 u138 u373 u374

theorem rup401 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = true) (v1 : P.sgn 0 8 = -1) : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause94 P h u373 u389 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup373 P h rejected)
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup399 P h rejected)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => clause9 P h u100 u136 u102 u138 u373 rejected)
  let u246 : P.lt 8 0 2 = true := (boolCases (P.lt 8 0 2)).resolve_right (fun rejected => rup164 P h u136 u138 v0 rejected u374 v1)
  rup330 P h v0 u246 v1

theorem rup402 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) (v1 : P.sgn 0 8 = -1) : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause94 P h u373 u389 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup373 P h rejected)
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup399 P h rejected)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => clause9 P h u100 u136 u102 u138 u373 rejected)
  let u246 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup194 P h u136 u138 v0 rejected u374 v1)
  rup386 P h v0 u246 v1

theorem rup403 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 8 = -1) : False :=
  let u244 : P.lt 8 0 1 = false := (boolCases (P.lt 8 0 1)).resolve_left (fun rejected => rup401 P h rejected v0)
  rup402 P h u244 v0

theorem rup404 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 1 = false) : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause94 P h u373 u389 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup373 P h rejected)
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup399 P h rejected)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => clause9 P h u100 u136 u102 u138 u373 rejected)
  let u377 : P.sgn 0 8 = 1 := (P.sgn_val 0 8 (by decide)).resolve_right (fun rejected => rup403 P h rejected)
  let u246 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup363 P h rejected v0 u377)
  rup212 P h u246 u136 u138 v0 u374 u377

theorem rup407 (P : Pattern elevenVertex0) (h : Satisfies P)  : False :=
  let u373 : P.sgn 0 4 = 1 := (P.sgn_val 0 4 (by decide)).resolve_right (fun rejected => rup369 P h rejected)
  let u389 : P.sgn 2 4 = -1 := (P.sgn_val 2 4 (by decide)).resolve_left (fun rejected => rup279 P h u373 rejected)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause94 P h u373 u389 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup373 P h rejected)
  let u138 : P.lt 5 0 2 = false := (boolCases (P.lt 5 0 2)).resolve_left (fun rejected => rup391 P h rejected)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => rup399 P h rejected)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => clause9 P h u100 u136 u102 u138 u373 rejected)
  let u377 : P.sgn 0 8 = 1 := (P.sgn_val 0 8 (by decide)).resolve_right (fun rejected => rup403 P h rejected)
  let u244 : P.lt 8 0 1 = true := (boolCases (P.lt 8 0 1)).resolve_right (fun rejected => rup404 P h rejected)
  let u246 : P.lt 8 0 2 = false := (boolCases (P.lt 8 0 2)).resolve_left (fun rejected => rup219 P h u138 u136 u244 rejected u374 u377)
  rup352 P h u246 u244 u377

end Thrackle.CensusElevenCompact0
