import ElevenCompact0Part003

namespace Thrackle.CensusElevenCompact0

set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem rup183 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 6 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 1 = false) (v4 : P.lt 7 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = -1) : False :=
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => rup182 P h rejected v1 v2 v3 v4 v5 v6)
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause25 P h v1 v0 v2 rejected v5 u375)
  clause37 P h v0 v3 u174 v4 u375 v6

theorem rup184 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 7 0 1 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 7 = -1) : False :=
  let u375 : P.sgn 0 6 = -1 := (P.sgn_val 0 6 (by decide)).resolve_left (fun rejected => rup182 P h rejected v0 v1 v2 v3 v4 v5)
  let u172 : P.lt 6 0 1 = false := (boolCases (P.lt 6 0 1)).resolve_left (fun rejected => rup183 P h rejected v0 v1 v2 v3 v4 v5)
  let u174 : P.lt 6 0 2 = true := (boolCases (P.lt 6 0 2)).resolve_right (fun rejected => clause27 P h u172 v2 rejected v3 u375 v5)
  clause22 P h v0 u172 v1 u174 v4 u375

theorem rup185 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = -1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup175 P h rejected v0 v1 v2 v3 v4 v5)
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup180 P h rejected v0 v1 v2 v3 v4 v5)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup184 P h v0 v1 rejected u210 v4 u376)
  clause55 P h u208 v2 u210 v3 u376 v5

theorem rup186 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 8 = -1) : False :=
  let u138 : P.lt 5 0 2 = true := (boolCases (P.lt 5 0 2)).resolve_right (fun rejected => rup165 P h rejected v1 v2 v3 v4 v5)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v4)
  let u136 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => clause8 P h v1 rejected u102 u138 v4 v0)
  rup185 P h u136 u138 v2 v3 v0 v5

theorem rup191 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = -1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => clause44 P h v0 v4 v3 v5 rejected v7)
  rup158 P h v0 v1 v2 v3 v6 u376

theorem rup192 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup191 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => clause52 P h u208 v3 v0 v4 rejected v6)
  rup153 P h u208 v1 v2 v0 v5 u376

theorem rup193 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup192 P h rejected v1 v2 v3 v4 v5 v6)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause54 P h rejected v3 u210 v4 v0 v6)
  rup148 P h u210 v1 v2 u208 v5 v0

theorem rup194 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = false) (v1 : P.lt 5 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = -1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup193 P h rejected v0 v1 v2 v3 v4 v5)
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup192 P h rejected v0 v1 v2 v3 v4 v5)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup163 P h v0 v1 rejected u210 v4 u376)
  clause46 P h u208 v2 u210 v3 u376 v5

theorem rup195 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 4 = -1) (v6 : P.sgn 0 8 = -1) : False :=
  let u136 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => rup194 P h rejected v2 v3 v4 v0 v6)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v5)
  clause11 P h v1 u136 u102 v2 v5 v0

theorem rup196 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = -1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause46 P h rejected v3 v0 v4 v6 v7)
  rup132 P h v0 v1 v2 u208 v5 v6

theorem rup197 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = -1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup196 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup127 P h rejected v1 v2 u210 v5 v0)
  clause52 P h u208 v3 u210 v4 v0 v6

theorem rup198 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = -1) : False :=
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup197 P h rejected v1 v2 v3 v4 v5 v6)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => clause54 P h v0 v3 rejected v4 u376 v6)
  rup137 P h u210 v1 v2 v0 v5 u376

theorem rup199 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 8 = -1) : False :=
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup198 P h rejected v1 v2 v3 v4 v0 v5)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup197 P h rejected v1 v2 v3 v4 v0 v5)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup142 P h v0 v1 v2 u208 rejected u376)
  clause44 P h u208 v3 u210 v4 u376 v5

theorem rup200 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 8 = -1) : False :=
  let u374 : P.sgn 0 5 = -1 := (P.sgn_val 0 5 (by decide)).resolve_left (fun rejected => rup195 P h rejected v1 v0 v2 v3 v4 v5)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v4)
  let u136 : P.lt 5 0 1 = true := (boolCases (P.lt 5 0 1)).resolve_right (fun rejected => clause7 P h v1 rejected u102 v0 v4 u374)
  rup199 P h u374 u136 v0 v2 v3 v5

theorem rup201 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = -1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup174 P h rejected v1 v2 v0 v5 v6)
  clause54 P h u208 v3 v0 v4 v6 v7

theorem rup202 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup201 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup179 P h rejected v1 v2 u210 v5 v0)
  clause44 P h u208 v3 u210 v4 v0 v6

theorem rup203 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = -1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup202 P h rejected v1 v2 v3 v4 v5 v6)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup169 P h u376 v1 v2 v0 rejected v5)
  clause52 P h v0 v3 u210 v4 u376 v6

theorem rup204 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 8 = -1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup202 P h rejected v1 v2 v3 v4 v0 v5)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup203 P h rejected v1 v2 v3 v4 v0 v5)
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup184 P h v1 v2 u208 rejected v0 u376)
  clause46 P h u208 v3 u210 v4 u376 v5

theorem rup205 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 4 0 1 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 8 = -1) : False :=
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause6 P h v1 rejected v4)
  let u138 : P.lt 5 0 2 = true := (boolCases (P.lt 5 0 2)).resolve_right (fun rejected => rup200 P h rejected v1 v2 v3 v4 v5)
  let u374 : P.sgn 0 5 = 1 := (P.sgn_val 0 5 (by decide)).resolve_right (fun rejected => clause12 P h v1 v0 u102 u138 v4 rejected)
  rup204 P h u374 v0 u138 v2 v3 v5

theorem rup209 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 1 = true) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup153 P h v3 v1 v2 v0 v6 rejected)
  clause51 P h v3 v4 v0 v5 u376 v7

theorem rup210 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup209 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup163 P h v1 v2 v0 u210 v5 rejected)
  clause53 P h v0 v3 u210 v4 u376 v6

theorem rup211 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup210 P h rejected v1 v2 v3 v4 v5 v6)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup148 P h rejected v1 v2 u208 v5 v0)
  clause43 P h u208 v3 u210 v4 v0 v6

theorem rup212 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup211 P h rejected v1 v2 v3 v0 v4 v5)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup210 P h rejected v1 v2 v3 v0 v4 v5)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => clause45 P h u208 v3 rejected v0 u376 v5)
  rup158 P h u208 v1 v2 u210 v4 u376

theorem rup216 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = 1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause50 P h rejected v4 v3 v5 v0 v7)
  rup163 P h v1 v2 u208 v3 v6 v0

theorem rup217 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup216 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause58 P h rejected v3 v0 v4 u376 v6)
  rup148 P h v0 v1 v2 u208 v5 u376

theorem rup218 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup217 P h rejected v1 v2 v3 v4 v5 v6)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => clause56 P h v0 v3 u210 v4 rejected v6)
  rup153 P h v0 v1 v2 u210 v5 u376

theorem rup219 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 5 0 1 = false) (v2 : P.lt 8 0 1 = true) (v3 : P.lt 8 0 2 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup217 P h rejected v1 v0 v2 v3 v4 v5)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup218 P h rejected v1 v0 v2 v3 v4 v5)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup158 P h u208 v1 v0 u210 v4 rejected)
  clause48 P h u208 v2 u210 v3 u376 v5

theorem rup222 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 2 = false) (v4 : P.lt 8 0 1 = true) (v5 : P.lt 8 0 2 = true) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = 1) : False :=
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause56 P h rejected v4 v3 v5 v0 v7)
  rup184 P h v1 v2 u208 v3 v6 v0

theorem rup223 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup222 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup179 P h rejected v1 v2 v0 v5 u376)
  clause48 P h u208 v3 v0 v4 u376 v6

theorem rup224 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup223 P h rejected v1 v2 v3 v4 v5 v6)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => clause50 P h v0 v3 u210 v4 rejected v6)
  rup174 P h v0 v1 v2 u210 v5 u376

theorem rup225 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = true) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup223 P h rejected v1 v2 v3 v0 v4 v5)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup224 P h rejected v1 v2 v3 v0 v4 v5)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup169 P h rejected v1 v2 u208 u210 v4)
  clause58 P h u208 v3 u210 v0 u376 v5

theorem rup227 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 7 0 2 = true) (v4 : P.lt 8 0 1 = false) (v5 : P.lt 8 0 2 = false) (v6 : P.sgn 0 5 = 1) (v7 : P.sgn 0 8 = 1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause45 P h rejected v4 v3 v5 v0 v7)
  rup169 P h v0 v1 v2 u208 v3 v6

theorem rup228 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup227 P h rejected v1 v2 v0 v3 v4 v5 v6)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => clause53 P h rejected v3 v0 v4 u376 v6)
  rup174 P h u208 v1 v2 v0 v5 u376

theorem rup229 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = true) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup228 P h rejected v1 v2 v3 v4 v5 v6)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => clause51 P h v0 v3 u210 v4 rejected v6)
  rup179 P h v0 v1 v2 u210 v5 u376

theorem rup230 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 1 = true) (v1 : P.lt 5 0 2 = true) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 5 = 1) (v5 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup228 P h rejected v0 v1 v2 v3 v4 v5)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup229 P h rejected v0 v1 v2 v3 v4 v5)
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup184 P h v0 v1 u208 u210 v4 rejected)
  clause43 P h u208 v2 u210 v3 u376 v5

theorem rup233 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = -1) (v7 : P.sgn 0 8 = 1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup127 P h rejected v1 v2 v0 v5 v6)
  clause51 P h u208 v3 v0 v4 v6 v7

theorem rup234 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => rup233 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u208 : P.lt 7 0 1 = false := (boolCases (P.lt 7 0 1)).resolve_left (fun rejected => rup132 P h u210 v1 v2 rejected v5 v0)
  clause45 P h u208 v3 u210 v4 v0 v6

theorem rup235 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.lt 8 0 2 = false) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup234 P h rejected v1 v2 v3 v4 v5 v6)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup142 P h v5 v1 v2 v0 rejected u376)
  clause43 P h v0 v3 u210 v4 u376 v6

theorem rup236 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 8 0 2 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = false) (v4 : P.sgn 0 5 = -1) (v5 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = 1 := (P.sgn_val 0 7 (by decide)).resolve_right (fun rejected => rup234 P h rejected v1 v2 v3 v0 v4 v5)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup235 P h rejected v1 v2 v3 v0 v4 v5)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => clause53 P h u208 v3 rejected v0 u376 v5)
  rup137 P h u210 v1 v2 u208 v4 u376

theorem rup238 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 2 = true) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 7 = 1) (v7 : P.sgn 0 8 = 1) : False :=
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup142 P h v5 v1 v2 rejected v0 v6)
  clause58 P h u208 v3 v0 v4 v6 v7

theorem rup239 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 7 = 1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = 1) : False :=
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => rup238 P h rejected v1 v2 v3 v4 v5 v0 v6)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => clause48 P h rejected v3 u210 v4 v0 v6)
  rup137 P h u210 v1 v2 u208 v5 v0

theorem rup240 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 7 0 1 = false) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 5 = -1) (v6 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup239 P h rejected v1 v2 v3 v4 v5 v6)
  let u210 : P.lt 7 0 2 = false := (boolCases (P.lt 7 0 2)).resolve_left (fun rejected => clause50 P h v0 v3 rejected v4 u376 v6)
  rup127 P h v0 v1 v2 u210 v5 u376

theorem rup241 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 5 = -1) (v1 : P.lt 5 0 1 = true) (v2 : P.lt 5 0 2 = false) (v3 : P.lt 8 0 1 = true) (v4 : P.lt 8 0 2 = true) (v5 : P.sgn 0 8 = 1) : False :=
  let u376 : P.sgn 0 7 = -1 := (P.sgn_val 0 7 (by decide)).resolve_left (fun rejected => rup239 P h rejected v1 v2 v3 v4 v0 v5)
  let u208 : P.lt 7 0 1 = true := (boolCases (P.lt 7 0 1)).resolve_right (fun rejected => rup240 P h rejected v1 v2 v3 v4 v0 v5)
  let u210 : P.lt 7 0 2 = true := (boolCases (P.lt 7 0 2)).resolve_right (fun rejected => clause56 P h u208 v3 rejected v4 u376 v5)
  rup132 P h u210 v1 v2 u208 v0 u376

theorem rup261 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.lt 1 3 4 = false) (v2 : P.sgn 2 4 = 1) : False :=
  let u380 : P.sgn 1 3 = 1 := (P.sgn_val 1 3 (by decide)).resolve_right (fun rejected => clause81 P h rejected)
  let u382 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause99 P h v1 v2 rejected)
  let u101 : P.lt 4 1 2 = true := (boolCases (P.lt 4 1 2)).resolve_right (fun rejected => clause87 P h rejected u380 u382 v1)
  let u102 : P.lt 4 0 2 = false := (boolCases (P.lt 4 0 2)).resolve_left (fun rejected => clause97 P h v1 v0 u382 v2 rejected)
  let u100 : P.lt 4 0 1 = true := (boolCases (P.lt 4 0 1)).resolve_right (fun rejected => clause95 P h v0 v2 u102 u382 rejected)
  clause0 P h u100 u101 u102

theorem rup266 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.lt 1 10 11 = false) (v2 : P.lt 10 1 2 = false) : False :=
  let u381 : P.sgn 1 11 = -1 := (P.sgn_val 1 11 (by decide)).resolve_left (fun rejected => clause82 P h rejected)
  let u388 : P.sgn 1 10 = -1 := (P.sgn_val 1 10 (by decide)).resolve_left (fun rejected => clause116 P h v1 v0 rejected)
  clause89 P h v2 u381 u388 v1

theorem rup268 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 1 10 11 = true) (v1 : P.lt 10 0 2 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = -1) : False :=
  let u388 : P.sgn 1 10 = -1 := (P.sgn_val 1 10 (by decide)).resolve_left (fun rejected => clause120 P h v0 v3 rejected)
  clause117 P h v0 v2 u388 v3 v1

theorem rup269 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 1 2 = false) (v1 : P.lt 10 0 1 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = -1) : False :=
  let u318 : P.lt 10 0 2 = false := (boolCases (P.lt 10 0 2)).resolve_left (fun rejected => clause5 P h v1 v0 rejected)
  let u57 : P.lt 1 10 11 = true := (boolCases (P.lt 1 10 11)).resolve_right (fun rejected => rup266 P h v2 rejected v0)
  rup268 P h u57 u318 v2 v3

theorem rup270 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 2 10 = -1) : False :=
  let u381 : P.sgn 1 11 = -1 := (P.sgn_val 1 11 (by decide)).resolve_left (fun rejected => clause82 P h rejected)
  let u317 : P.lt 10 1 2 = true := (boolCases (P.lt 10 1 2)).resolve_right (fun rejected => rup269 P h rejected v0 v1 v2)
  let u318 : P.lt 10 0 2 = false := (boolCases (P.lt 10 0 2)).resolve_left (fun rejected => clause90 P h rejected u317 v2)
  let u57 : P.lt 1 10 11 = false := (boolCases (P.lt 1 10 11)).resolve_left (fun rejected => rup268 P h rejected u318 v1 v2)
  let u388 : P.sgn 1 10 = 1 := (P.sgn_val 1 10 (by decide)).resolve_right (fun rejected => clause85 P h v0 u381 rejected u57)
  clause116 P h u57 v1 u388

theorem rup271 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 1 2 = true) (v1 : P.lt 10 0 1 = true) (v2 : P.sgn 2 10 = -1) : False :=
  let u318 : P.lt 10 0 2 = false := (boolCases (P.lt 10 0 2)).resolve_left (fun rejected => clause90 P h rejected v0 v2)
  clause4 P h v1 v0 u318

theorem rup272 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.sgn 2 10 = -1) : False :=
  let u381 : P.sgn 1 11 = -1 := (P.sgn_val 1 11 (by decide)).resolve_left (fun rejected => clause82 P h rejected)
  let u316 : P.lt 10 0 1 = true := (boolCases (P.lt 10 0 1)).resolve_right (fun rejected => rup270 P h rejected v0 v1)
  let u317 : P.lt 10 1 2 = false := (boolCases (P.lt 10 1 2)).resolve_left (fun rejected => rup271 P h rejected u316 v1)
  let u57 : P.lt 1 10 11 = true := (boolCases (P.lt 1 10 11)).resolve_right (fun rejected => rup266 P h v0 rejected u317)
  let u388 : P.sgn 1 10 = 1 := (P.sgn_val 1 10 (by decide)).resolve_right (fun rejected => clause86 P h u316 u381 rejected u57)
  clause120 P h u57 v1 u388

theorem rup276 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 4 0 1 = true) (v1 : P.lt 4 0 2 = false) : False :=
  let u380 : P.sgn 1 3 = 1 := (P.sgn_val 1 3 (by decide)).resolve_right (fun rejected => clause81 P h rejected)
  let u382 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause83 P h v0 u380 rejected)
  let u22 : P.lt 1 3 4 = false := (boolCases (P.lt 1 3 4)).resolve_left (fun rejected => clause84 P h v0 u380 u382 rejected)
  let u101 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => clause0 P h v0 rejected v1)
  clause87 P h u101 u380 u382 u22

theorem rup279 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 4 = 1) (v1 : P.sgn 2 4 = 1) : False :=
  let u380 : P.sgn 1 3 = 1 := (P.sgn_val 1 3 (by decide)).resolve_right (fun rejected => clause81 P h rejected)
  let u22 : P.lt 1 3 4 = true := (boolCases (P.lt 1 3 4)).resolve_right (fun rejected => rup261 P h v0 rejected v1)
  let u382 : P.sgn 1 4 = 1 := (P.sgn_val 1 4 (by decide)).resolve_right (fun rejected => clause96 P h u22 v0 rejected)
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => clause84 P h rejected u380 u382 u22)
  let u101 : P.lt 4 1 2 = false := (boolCases (P.lt 4 1 2)).resolve_left (fun rejected => clause88 P h rejected u380 u382 u22)
  let u102 : P.lt 4 0 2 = true := (boolCases (P.lt 4 0 2)).resolve_right (fun rejected => clause95 P h v0 v1 rejected u382 u100)
  clause1 P h u100 u101 u102

theorem rup280 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 1 10 11 = true) (v1 : P.lt 10 0 1 = false) (v2 : P.sgn 0 10 = -1) (v3 : P.sgn 2 10 = 1) : False :=
  let u388 : P.sgn 1 10 = -1 := (P.sgn_val 1 10 (by decide)).resolve_left (fun rejected => clause119 P h v0 v2 rejected v1 v3)
  clause118 P h v0 v2 u388 v3

theorem rup281 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 1 = false) (v1 : P.sgn 0 10 = -1) (v2 : P.sgn 2 10 = 1) : False :=
  let u381 : P.sgn 1 11 = -1 := (P.sgn_val 1 11 (by decide)).resolve_left (fun rejected => clause82 P h rejected)
  let u57 : P.lt 1 10 11 = false := (boolCases (P.lt 1 10 11)).resolve_left (fun rejected => rup280 P h rejected v0 v1 v2)
  let u388 : P.sgn 1 10 = 1 := (P.sgn_val 1 10 (by decide)).resolve_right (fun rejected => clause85 P h v0 u381 rejected u57)
  clause116 P h u57 v1 u388

theorem rup291 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 5 0 2 = false) (v1 : P.lt 4 0 2 = false) (v2 : P.lt 8 0 1 = false) (v3 : P.lt 8 0 2 = false) (v4 : P.sgn 0 4 = -1) (v5 : P.sgn 0 5 = 1) (v6 : P.sgn 0 8 = 1) : False :=
  let u100 : P.lt 4 0 1 = false := (boolCases (P.lt 4 0 1)).resolve_left (fun rejected => rup276 P h rejected v1)
  let u136 : P.lt 5 0 1 = false := (boolCases (P.lt 5 0 1)).resolve_left (fun rejected => clause11 P h u100 rejected v1 v0 v4 v5)
  rup212 P h v3 u136 v0 v2 v5 v6

theorem rup298 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 10 = 1) (v1 : P.lt 10 0 2 = false) : False :=
  let u395 : P.sgn 2 10 = -1 := (P.sgn_val 2 10 (by decide)).resolve_left (fun rejected => clause115 P h v0 rejected)
  clause114 P h v0 u395 v1

theorem rup299 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = false) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 9 = 1) : False :=
  let u379 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => rup298 P h rejected v0)
  clause71 P h v1 v3 v2 v0 v4 u379

theorem rup300 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.sgn 0 10 = -1) (v1 : P.lt 10 0 2 = true) : False :=
  let u395 : P.sgn 2 10 = 1 := (P.sgn_val 2 10 (by decide)).resolve_right (fun rejected => rup272 P h v0 rejected)
  clause113 P h v0 u395 v1

theorem rup301 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 2 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.lt 10 0 1 = true) (v4 : P.sgn 0 9 = 1) : False :=
  let u379 : P.sgn 0 10 = -1 := (P.sgn_val 0 10 (by decide)).resolve_left (fun rejected => clause72 P h v1 v3 v2 v0 v4 rejected)
  rup300 P h u379 v0

theorem rup302 (P : Pattern elevenVertex0) (h : Satisfies P) (v0 : P.lt 10 0 1 = true) (v1 : P.lt 9 0 1 = false) (v2 : P.lt 9 0 2 = false) (v3 : P.sgn 0 9 = 1) : False :=
  let u318 : P.lt 10 0 2 = true := (boolCases (P.lt 10 0 2)).resolve_right (fun rejected => rup299 P h rejected v1 v2 v0 v3)
  rup301 P h u318 v1 v2 v0 v3

end Thrackle.CensusElevenCompact0
