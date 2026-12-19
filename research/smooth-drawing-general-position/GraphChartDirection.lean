import Mathlib.Tactic

namespace GraphChartDirection

def shear (t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (v.1+t*v.2, v.2)

theorem inverse (t : ℝ) : Function.LeftInverse (shear (-t)) (shear t) := by
  intro v
  apply Prod.ext
  · unfold shear
    dsimp
    ring
  · rfl

/-- A finite set of nonzero tangent directions can all avoid the vertical line. -/
theorem finite_no_vertical {I : Type*} [Fintype I] (v : I → ℝ × ℝ)
    (hv : ∀ i, v i ≠ 0) : ∃ t : ℝ, ∀ i, (shear t (v i)).1 ≠ 0 := by
  classical
  let forbid (i : I) := -(v i).1/(v i).2
  let t := 1 + ∑ i, |forbid i|
  refine ⟨t, ?_⟩
  intro i h
  have hLt : forbid i < t := by
    have hBound : |forbid i| ≤ ∑ j, |forbid j| :=
      Finset.single_le_sum (fun (j : I) _ => abs_nonneg (forbid j)) (Finset.mem_univ i)
    have hAbs := le_abs_self (forbid i)
    dsimp [t]
    linarith
  by_cases hy : (v i).2 = 0
  · have hx : (v i).1 = 0 := by simpa [shear,hy] using h
    exact hv i (Prod.ext hx hy)
  · apply hLt.ne
    unfold forbid
    apply (div_eq_iff hy).2
    unfold shear at h
    dsimp at h
    linarith

noncomputable def slope (v : ℝ × ℝ) : ℝ := v.2/v.1

theorem distinct_slopes {t : ℝ} {v w : ℝ × ℝ} (hv : (shear t v).1 ≠ 0)
    (hw : (shear t w).1 ≠ 0) (hDet : v.1*w.2-v.2*w.1 ≠ 0) :
    slope (shear t v) ≠ slope (shear t w) := by
  intro h
  unfold slope at h
  have hp := (div_eq_div_iff hv hw).mp h
  unfold shear at hp
  dsimp at hp
  apply hDet
  nlinarith

end GraphChartDirection

#print axioms GraphChartDirection.finite_no_vertical
#print axioms GraphChartDirection.distinct_slopes
