import Target
import SmoothCrossingData
import OutgoingTangents
import ShortChords
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

namespace AnchoredRotation

open SmoothCrossingData OutgoingTangents

def dot (r u : P30) : ℝ := r.1 * u.1 + r.2 * u.2

def inLeftHalf (r u : P30) : Prop := 0 < determinant r u

/-- Start immediately after the anchor and turn counterclockwise. -/
def precedes (r u w : P30) : Prop :=
  (inLeftHalf r u ∧ ¬ inLeftHalf r w) ∨
    ((inLeftHalf r u ↔ inLeftHalf r w) ∧ 0 < determinant u w)

theorem dot_det_identity (r u w : P30) :
    dot r u * determinant r w - dot r w * determinant r u =
      dot r r * determinant u w := by
  unfold dot determinant
  ring

theorem dot_self_pos {r : P30} (hr : r ≠ 0) : 0 < dot r r := by
  unfold dot
  by_cases hx : r.1 = 0
  · have hy : r.2 ≠ 0 := fun hy => hr (Prod.ext hx hy)
    rw [hx, zero_mul, zero_add]
    exact mul_self_pos.mpr hy
  · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr hx) (mul_self_nonneg _)

noncomputable def halfSlope (r u : P30) : ℝ := -(dot r u) / determinant r u

theorem halfSlope_lt_iff {r u w : P30} (hr : r ≠ 0)
    (hprod : 0 < determinant r u * determinant r w) :
    halfSlope r u < halfSlope r w ↔ 0 < determinant u w := by
  have hzero := ne_of_gt hprod
  have hu := (mul_ne_zero_iff.mp hzero).1
  have hw := (mul_ne_zero_iff.mp hzero).2
  have heq : halfSlope r w - halfSlope r u =
      (dot r u * determinant r w - dot r w * determinant r u) /
        (determinant r u * determinant r w) := by
    unfold halfSlope
    field_simp
    ring
  rw [← sub_pos, heq, dot_det_identity,
    div_pos_iff_of_pos_right hprod, mul_pos_iff_of_pos_left (dot_self_pos hr)]

theorem same_half_product_pos {r u w : P30}
    (hu : determinant r u ≠ 0) (hw : determinant r w ≠ 0)
    (hsame : inLeftHalf r u ↔ inLeftHalf r w) :
    0 < determinant r u * determinant r w := by
  by_cases hleft : inLeftHalf r u
  · exact mul_pos hleft (hsame.mp hleft)
  · have hleft' : ¬inLeftHalf r w := fun h => hleft (hsame.mpr h)
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt hleft) hu)
      (lt_of_le_of_ne (le_of_not_gt hleft') hw)

theorem precedes_trans {r u w z : P30}
    (hr : r ≠ 0) (hu : determinant r u ≠ 0) (hw : determinant r w ≠ 0)
    (hz : determinant r z ≠ 0) (huw : precedes r u w) (hwz : precedes r w z) :
    precedes r u z := by
  rcases huw with hcross | ⟨huwSame, huwDet⟩
  · rcases hwz with ⟨hwPos, _⟩ | ⟨hwzSame, _⟩
    · exact False.elim (hcross.2 hwPos)
    · exact Or.inl ⟨hcross.1, fun hzPos => hcross.2 (hwzSame.mpr hzPos)⟩
  · rcases hwz with ⟨hwPos, hzNeg⟩ | ⟨hwzSame, hwzDet⟩
    · exact Or.inl ⟨huwSame.mpr hwPos, hzNeg⟩
    · have huzSame := huwSame.trans hwzSame
      have h₁ := halfSlope_lt_iff hr (same_half_product_pos hu hw huwSame)
      have h₂ := halfSlope_lt_iff hr (same_half_product_pos hw hz hwzSame)
      have h₃ := halfSlope_lt_iff hr (same_half_product_pos hu hz huzSame)
      exact Or.inr ⟨huzSame, h₃.mp ((h₁.mpr huwDet).trans (h₂.mpr hwzDet))⟩

theorem precedes_irrefl (r u : P30) : ¬ precedes r u u := by
  simp [precedes, determinant, mul_comm]

theorem precedes_total {r u w : P30} (huw : determinant u w ≠ 0) :
    precedes r u w ∨ precedes r w u := by
  by_cases hu : inLeftHalf r u <;> by_cases hw : inLeftHalf r w
  · have hs := lt_or_gt_of_ne huw
    rw [← neg_pos, ← determinant_swap] at hs
    simpa [precedes, hu, hw, or_comm] using hs
  · exact Or.inl (Or.inl ⟨hu, hw⟩)
  · exact Or.inr (Or.inl ⟨hw, hu⟩)
  · have hs := lt_or_gt_of_ne huw
    rw [← neg_pos, ← determinant_swap] at hs
    simpa [precedes, hu, hw, or_comm] using hs

theorem precedes_congr {r u w r' u' w' : P30}
    (hu : inLeftHalf r u ↔ inLeftHalf r' u') (hw : inLeftHalf r w ↔ inLeftHalf r' w')
    (huw : 0 < determinant u w ↔ 0 < determinant u' w') :
    precedes r u w ↔ precedes r' u' w' := by
  simp only [precedes, hu, hw, huw]



/-- Coordinates in the positively oriented frame determined by the anchor. -/
def relativeCoordinates (r u : P30) : ℂ := ⟨dot r u, determinant r u⟩

open Classical in
noncomputable def relativeAngle (r u : P30) : ℝ :=
  (relativeCoordinates r u).arg + if inLeftHalf r u then 0 else 2 * Real.pi

theorem arg_bounds_of_left {r u : P30} (h : inLeftHalf r u) :
    0 ≤ (relativeCoordinates r u).arg ∧ (relativeCoordinates r u).arg < Real.pi :=
  ⟨Complex.arg_nonneg_iff.mpr h.le, Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩

theorem arg_bounds_of_right {r u : P30} (h : ¬ inLeftHalf r u) (hne : determinant r u ≠ 0) :
    -Real.pi < (relativeCoordinates r u).arg ∧ (relativeCoordinates r u).arg < 0 :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr (lt_of_le_of_ne (le_of_not_gt h) hne)⟩

theorem relative_det_formula (r u w : P30) :
    ‖relativeCoordinates r u‖ * ‖relativeCoordinates r w‖ *
      Real.sin ((relativeCoordinates r w).arg - (relativeCoordinates r u).arg) =
      dot r r * determinant u w := by
  rw [← dot_det_identity, Real.sin_sub]
  have huCos := Complex.norm_mul_cos_arg (relativeCoordinates r u)
  have huSin := Complex.norm_mul_sin_arg (relativeCoordinates r u)
  have hwCos := Complex.norm_mul_cos_arg (relativeCoordinates r w)
  have hwSin := Complex.norm_mul_sin_arg (relativeCoordinates r w)
  change _ = (relativeCoordinates r u).re * (relativeCoordinates r w).im -
    (relativeCoordinates r w).re * (relativeCoordinates r u).im
  rw [← huCos, ← huSin, ← hwCos, ← hwSin]
  ring

theorem arg_lt_iff_det_pos {r u w : P30} (hr : r ≠ 0)
    (hu : determinant r u ≠ 0) (hw : determinant r w ≠ 0)
    (hsame : inLeftHalf r u ↔ inLeftHalf r w) :
    (relativeCoordinates r u).arg < (relativeCoordinates r w).arg ↔ 0 < determinant u w := by
  have hp (x : P30) (hx : determinant r x ≠ 0) : 0 < ‖relativeCoordinates r x‖ := by
    apply norm_pos_iff.mpr
    intro hz
    apply hx
    exact congrArg Complex.im hz
  have hprod := mul_pos (hp u hu) (hp w hw)
  have hdif : -Real.pi <
      (relativeCoordinates r w).arg - (relativeCoordinates r u).arg ∧
      (relativeCoordinates r w).arg - (relativeCoordinates r u).arg < Real.pi := by
    by_cases h : inLeftHalf r u
    · obtain ⟨hu₁, hu₂⟩ := arg_bounds_of_left h
      obtain ⟨hw₁, hw₂⟩ := arg_bounds_of_left (hsame.mp h)
      constructor <;> linarith
    · obtain ⟨hu₁, hu₂⟩ := arg_bounds_of_right h hu
      obtain ⟨hw₁, hw₂⟩ := arg_bounds_of_right (fun hw => h (hsame.mpr hw)) hw
      constructor <;> linarith
  rw [← mul_pos_iff_of_pos_left (dot_self_pos hr), ← relative_det_formula,
    mul_pos_iff_of_pos_left hprod]
  constructor
  · intro h
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr h) hdif.2
  · intro h
    by_contra! hle
    exact (not_lt_of_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr hle) hdif.1.le)) h

/-- The determinant comparisons are exactly the order of the counterclockwise arguments. -/
theorem precedes_iff_relativeAngle_lt {r u w : P30} (hr : r ≠ 0)
    (hu : determinant r u ≠ 0) (hw : determinant r w ≠ 0) :
    precedes r u w ↔ relativeAngle r u < relativeAngle r w := by
  by_cases huLeft : inLeftHalf r u <;> by_cases hwLeft : inLeftHalf r w
  · have hsame : inLeftHalf r u ↔ inLeftHalf r w := iff_of_true huLeft hwLeft
    simpa [precedes, relativeAngle, huLeft, hwLeft] using (arg_lt_iff_det_pos hr hu hw hsame).symm
  · have huBound := (arg_bounds_of_left huLeft).2
    have hwBound := (arg_bounds_of_right hwLeft hw).1
    simp [precedes, relativeAngle, huLeft, hwLeft]
    linarith
  · have huBound := (arg_bounds_of_right huLeft hu).1
    have hwBound := (arg_bounds_of_left hwLeft).2
    simp [precedes, relativeAngle, huLeft, hwLeft]
    linarith
  · have hsame : inLeftHalf r u ↔ inLeftHalf r w := iff_of_false huLeft hwLeft
    simpa [precedes, relativeAngle, huLeft, hwLeft] using (arg_lt_iff_det_pos hr hu hw hsame).symm

open Set ShortChords

variable {n m : ℕ} {points : Fin n → P30} {tail head : Fin m → Fin n}
variable {curves : Fin m → ℝ → P30}

/-- Small chords induce the same comparisons after any incident anchor. -/
theorem uniform_chord_comparisons (h : drawing30 points tail head curves) (v : Fin n) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ∀ r e f : Fin m,
      incident tail head v r → incident tail head v e → incident tail head v f →
      r ≠ e → r ≠ f → e ≠ f →
      (precedes (chord tail curves v r t) (chord tail curves v e t) (chord tail curves v f t) ↔
        precedes (outgoing tail curves v r) (outgoing tail curves v e) (outgoing tail curves v f)) := by
  obtain ⟨δ, hδ, hpair⟩ := uniform_short_chord_signs h v
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro t ht r e f hr he hf hre hrf hef
  have htδ : t ∈ Ioo (0 : ℝ) δ := ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
  exact precedes_congr (hpair t htδ r e hr he hre).1 (hpair t htδ r f hr hf hrf).1
    (hpair t htδ e f he hf hef).1

end AnchoredRotation

#print axioms AnchoredRotation.precedes_trans
#print axioms AnchoredRotation.precedes_total
#print axioms AnchoredRotation.uniform_chord_comparisons
#print axioms AnchoredRotation.precedes_iff_relativeAngle_lt
