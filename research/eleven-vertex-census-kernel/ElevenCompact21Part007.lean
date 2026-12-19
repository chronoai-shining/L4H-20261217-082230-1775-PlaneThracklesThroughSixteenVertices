import ElevenCompact21Part006

namespace Thrackle.CensusElevenCompact21

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem rup373 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 9 = -1) (v1 : P.lt 9 0 2 = false) : False :=
  let u287 : P.lt 9 1 2 = true := (boolCases (P.lt 9 1 2)).resolve_right (fun rejected => rup372 P h rejected v1 v0)
  rup363 P h u287 v1 v0

theorem rup374 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 2 9 = 1) (v4 : P.sgn 2 10 = 1) : False :=
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => clause92 P h v0 rejected v4)
  clause87 P h v2 v0 v1 u323 v3 v4

theorem rup375 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 9 1 2 = true) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 2 9 = 1) : False :=
  let u408 : P.sgn 2 10 = 1 := (P.sgn_val 2 10 (by decide)).resolve_right (fun rejected => rup370 P h rejected v0)
  rup374 P h v0 v1 v2 v3 u408

theorem rup376 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 2 9 = 1) : False :=
  let u324 : P.lt 10 0 2 = false := (boolCases (P.lt 10 0 2)).resolve_left (fun rejected => rup375 P h rejected v0 v1 v2)
  let u392 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => rup365 P h rejected u324)
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => rup367 P h rejected u324)
  let u408 : P.sgn 2 10 = -1 := (P.sgn_val 2 10 (by decide)).resolve_left (fun rejected => rup120 P h u392 rejected)
  clause85 P h v1 u324 v0 u323 v2 u408

theorem rup377 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 2 7 = -1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u407 : P.sgn 2 9 = 1 := (P.sgn_val 2 9 (by decide)).resolve_right (fun rejected => rup373 P h rejected v1)
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup376 P h rejected v1 u407)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup290 P h u287 u107 v1 rejected u407)
  let u215 : P.lt 7 1 2 = false := (boolCases (P.lt 7 1 2)).resolve_left (fun rejected => rup284 P h v2 rejected v0 u287 v1 u407)
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause2 P h rejected u215 v0)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup265 P h u214 u107 u215 rejected)
  clause101 P h u389 u397 u214 v2 v0

theorem rup378 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.lt 9 0 2 = false) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u407 : P.sgn 2 9 = 1 := (P.sgn_val 2 9 (by decide)).resolve_right (fun rejected => rup373 P h rejected v1)
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup376 P h rejected v1 u407)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup290 P h u287 u107 v1 rejected u407)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup377 P h rejected v1 v0)
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup271 P h v0 rejected u216 u287 v1 u407)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause1 P h rejected u215 u216)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup224 P h rejected u107 u214 u215)
  clause100 P h u389 u397 u214 v0 u216

theorem rup379 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.lt 9 0 2 = false) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u407 : P.sgn 2 9 = 1 := (P.sgn_val 2 9 (by decide)).resolve_right (fun rejected => rup373 P h rejected v1)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup378 P h rejected v1)
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup376 P h rejected v1 u407)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup290 P h u287 u107 v1 rejected u407)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup362 P h rejected v0 u389 u405)
  rup289 P h u287 v0 u216 v1 u405 u407

theorem rup380 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 9 0 2 = false) (v2 : P.sgn 2 9 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup290 P h v0 u107 v1 rejected v2)
  let u215 : P.lt 7 1 2 = false := (boolCases (P.lt 7 1 2)).resolve_left (fun rejected => rup379 P h rejected v1)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup378 P h rejected v1)
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup358 P h rejected u215 u389 u405)
  rup278 P h u405 u215 u216 v0 v1 v2

theorem rup381 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) (v1 : P.sgn 2 9 = 1) : False :=
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup376 P h rejected v0 v1)
  rup380 P h u287 v0 v1

theorem rup382 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 0 2 = false) : False :=
  let u407 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup381 P h v0 rejected)
  rup373 P h u407 v0

theorem rup383 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = false) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 2 9 = 1) : False :=
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u392 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => rup365 P h rejected v1)
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => rup367 P h rejected v1)
  let u408 : P.sgn 2 10 = -1 := (P.sgn_val 2 10 (by decide)).resolve_left (fun rejected => rup120 P h u392 rejected)
  clause88 P h u288 v1 v0 u323 v2 u408

theorem rup384 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 9 = 1) (v1 : P.lt 9 1 2 = false) : False :=
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u286 : P.lt 9 0 1 = true := (boolCases (P.lt 9 0 1)).resolve_right (fun rejected => clause3 P h rejected v1 u288)
  let u324 : P.lt 10 0 2 = true := (boolCases (P.lt 10 0 2)).resolve_right (fun rejected => rup383 P h v1 rejected v0)
  let u408 : P.sgn 2 10 = 1 := (P.sgn_val 2 10 (by decide)).resolve_right (fun rejected => rup370 P h rejected u324)
  let u392 : P.sgn 0 10 = 1 := (P.sgn_val 0 10 (by decide)).resolve_right (fun rejected => rup120 P h rejected u408)
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => clause92 P h u324 rejected u408)
  let u322 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => clause5 P h rejected u323 u324)
  let u391 : P.sgn 0 9 = -1 := (P.sgn_val 0 9 (by decide)).resolve_left (fun rejected => clause7 P h u286 u322 u288 u324 rejected u392)
  let u399 : P.sgn 1 9 = 1 := (P.sgn_val 1 9 (by decide)).resolve_right (fun rejected => rup292 P h v1 u288 u322 u324 u392 rejected v0)
  clause112 P h u391 u399 u286 v0 u288

theorem rup385 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 1 2 = false) (v2 : P.sgn 2 9 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause2 P h rejected v1 v0)
  let u287 : P.lt 9 1 2 = true := (boolCases (P.lt 9 1 2)).resolve_right (fun rejected => rup384 P h v2 rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup313 P h u287 u107 u288 rejected v2)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup265 P h u214 u107 v1 rejected)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => clause101 P h u389 u397 u214 rejected v0)
  rup307 P h u405 v1 v0 u287 u288 v2

theorem rup386 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.sgn 2 9 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u287 : P.lt 9 1 2 = true := (boolCases (P.lt 9 1 2)).resolve_right (fun rejected => rup384 P h v1 rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup313 P h u287 u107 u288 rejected v1)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup385 P h rejected v0 v1)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup358 P h u216 v0 u389 rejected)
  rup312 P h u287 v0 u216 u288 u405 v1

theorem rup387 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = -1) (v1 : P.sgn 2 9 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup386 P h rejected v1)
  let u287 : P.lt 9 1 2 = true := (boolCases (P.lt 9 1 2)).resolve_right (fun rejected => rup384 P h v1 rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup313 P h u287 u107 u288 rejected v1)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup302 P h v0 u215 rejected u287 u288 v1)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause1 P h rejected u215 u216)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause100 P h u389 rejected u214 v0 u216)
  rup224 P h u397 u107 u214 u215

theorem rup388 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = true) (v1 : P.sgn 2 9 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u405 : P.sgn 2 7 = 1 := (P.sgn_val 2 7 (by decide)).resolve_right (fun rejected => rup387 P h rejected v1)
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup386 P h rejected v1)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup313 P h v0 u107 u288 rejected v1)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup362 P h rejected u215 u389 u405)
  rup296 P h u216 u215 v0 u288 u405 v1

theorem rup389 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 9 = 1) : False :=
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup388 P h rejected v0)
  rup384 P h v0 u287

theorem rup390 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 9 1 2 = true) (v2 : P.sgn 2 10 = 1) : False :=
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u407 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup389 P h rejected)
  let u323 : P.lt 10 1 2 = true := (boolCases (P.lt 10 1 2)).resolve_right (fun rejected => clause90 P h u288 v0 v1 rejected u407 v2)
  clause92 P h v0 u323 v2

theorem rup391 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 9 1 2 = true) : False :=
  let u408 : P.sgn 2 10 = -1 := (P.sgn_val 2 10 (by decide)).resolve_left (fun rejected => rup390 P h v0 v1 rejected)
  rup370 P h u408 v0

theorem rup392 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 9 1 2 = true) : False :=
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u407 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup389 P h rejected)
  let u324 : P.lt 10 0 2 = false := (boolCases (P.lt 10 0 2)).resolve_left (fun rejected => rup391 P h rejected v0)
  let u392 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => rup365 P h rejected u324)
  let u323 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => rup367 P h rejected u324)
  let u408 : P.sgn 2 10 = -1 := (P.sgn_val 2 10 (by decide)).resolve_left (fun rejected => rup120 P h u392 rejected)
  clause89 P h u288 u324 v0 u323 u407 u408

theorem rup395 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = true) (v1 : P.sgn 2 7 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u407 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup389 P h rejected)
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup392 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup335 P h u407 u107 u287 u288 rejected)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup362 P h rejected v0 u389 v1)
  rup323 P h v0 u216 u287 u288 v1 u407

theorem rup396 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) (v1 : P.sgn 2 7 = 1) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u407 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup389 P h rejected)
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup392 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup335 P h u407 u107 u287 u288 rejected)
  let u216 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup358 P h rejected v0 u389 v1)
  rup328 P h v0 u216 u287 u288 v1 u407

theorem rup397 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.sgn 2 7 = 1) : False :=
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup396 P h rejected v0)
  rup395 P h u215 v0

theorem rup398 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 7 1 2 = false) : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u407 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup389 P h rejected)
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup392 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup335 P h u407 u107 u287 u288 rejected)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup397 P h rejected)
  let u214 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause2 P h rejected v1 v0)
  let u397 : P.sgn 1 7 = 1 := (P.sgn_val 1 7 (by decide)).resolve_right (fun rejected => clause101 P h u389 rejected u214 u405 v0)
  rup265 P h u214 u107 v1 u397

theorem rup399 (P : Pattern elevenVertex21) (h : Satisfies P) (v0 : P.lt 7 1 2 = false) : False :=
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u407 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup389 P h rejected)
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup392 P h rejected)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup397 P h rejected)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup398 P h rejected v0)
  rup318 P h u405 v0 u216 u287 u288 u407

theorem rup404 (P : Pattern elevenVertex21) (h : Satisfies P)  : False :=
  let u107 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => rup342 P h rejected)
  let u288 : P.lt 9 0 2 = true := (boolCases (P.lt 9 0 2)).resolve_right (fun rejected => rup382 P h rejected)
  let u407 : P.sgn 2 9 = -1 := (P.sgn_val 2 9 (by decide)).resolve_left (fun rejected => rup389 P h rejected)
  let u287 : P.lt 9 1 2 = false := (boolCases (P.lt 9 1 2)).resolve_left (fun rejected => rup392 P h rejected)
  let u389 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup335 P h u407 u107 u287 u288 rejected)
  let u405 : P.sgn 2 7 = -1 := (P.sgn_val 2 7 (by decide)).resolve_left (fun rejected => rup397 P h rejected)
  let u215 : P.lt 7 1 2 = true := (boolCases (P.lt 7 1 2)).resolve_right (fun rejected => rup399 P h rejected)
  let u216 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup334 P h u407 u215 rejected u287 u288 u405)
  let u214 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause1 P h rejected u215 u216)
  let u397 : P.sgn 1 7 = -1 := (P.sgn_val 1 7 (by decide)).resolve_left (fun rejected => rup224 P h rejected u107 u214 u215)
  clause100 P h u389 u397 u214 u405 u216

end Thrackle.CensusElevenCompact21
