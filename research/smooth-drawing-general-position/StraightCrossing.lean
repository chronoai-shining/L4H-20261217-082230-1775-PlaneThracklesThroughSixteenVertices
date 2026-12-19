import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered

open Filter Set
open scoped Topology

namespace StraightCrossing

theorem local_signs {f : ℝ → ℝ} {c d : ℝ}
    (hz : f c = 0) (hd : HasDerivAt f d c) (hpos : 0 < d) :
    (∀ᶠ t in 𝓝[<] c, f t < 0) ∧ (∀ᶠ t in 𝓝[>] c, 0 < f t) := by
  have hs := (hasDerivAt_iff_tendsto_slope.mp hd).eventually (Ioi_mem_nhds hpos)
  constructor
  · have hm : 𝓝[<] c ≤ 𝓝[≠] c :=
      nhdsWithin_mono c (fun _ h => ne_of_lt h)
    filter_upwards [hs.filter_mono hm, eventually_mem_nhdsWithin] with t ht htc
    change 0 < slope f c t at ht
    rw [slope_def_field, hz, sub_zero] at ht
    exact ((div_pos_iff.mp ht).resolve_left fun h => not_lt_of_gt (sub_neg.mpr htc) h.2).1
  · have hm : 𝓝[>] c ≤ 𝓝[≠] c :=
      nhdsWithin_mono c (fun _ h => ne_of_gt h)
    filter_upwards [hs.filter_mono hm, eventually_mem_nhdsWithin] with t ht hct
    change 0 < slope f c t at ht
    rw [slope_def_field, hz, sub_zero] at ht
    exact ((div_pos_iff.mp ht).resolve_right fun h => not_lt_of_gt (sub_pos.mpr hct) h.2).1

/-- The direction of a single transverse crossing of the horizontal
axis determines the signs at both ends of the interval. -/
theorem positive_derivative_endpoint_signs {f : ℝ → ℝ} {a b c d : ℝ}
    (hac : a < c) (hcb : c < b) (hcont : ContinuousOn f (Icc a b))
    (hz : f c = 0) (hd : HasDerivAt f d c) (hpos : 0 < d)
    (unique : ∀ x ∈ Icc a b, f x = 0 → x = c) :
    f a < 0 ∧ 0 < f b := by
  obtain ⟨hleft, hright⟩ := local_signs hz hd hpos
  have ha : ∀ᶠ x in 𝓝 c, a < x := Ioi_mem_nhds hac
  have hb : ∀ᶠ x in 𝓝 c, x < b := Iio_mem_nhds hcb
  have hevl : ∀ᶠ x in 𝓝[<] c, a < x := ha.filter_mono nhdsWithin_le_nhds
  have hevr : ∀ᶠ x in 𝓝[>] c, x < b := hb.filter_mono nhdsWithin_le_nhds
  obtain ⟨u, hnu, hau, huc⟩ := (hleft.and (hevl.and eventually_mem_nhdsWithin)).exists
  obtain ⟨v, hpv, hvb, hcv⟩ := (hright.and (hevr.and eventually_mem_nhdsWithin)).exists
  constructor
  · by_contra! h
    have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right (le_trans huc.le hcb.le)
    obtain ⟨x, hx, hfx⟩ :=
      intermediate_value_Icc' hau.le (hcont.mono hsub) ⟨hnu.le, h⟩
    exact (ne_of_lt (lt_of_le_of_lt hx.2 huc)) (unique x (hsub hx) hfx)
  · by_contra! h
    have hsub : Icc v b ⊆ Icc a b := Icc_subset_Icc_left (le_trans hac.le hcv.le)
    obtain ⟨x, hx, hfx⟩ :=
      intermediate_value_Icc' hvb.le (hcont.mono hsub) ⟨h, hpv.le⟩
    exact (ne_of_gt (lt_of_lt_of_le hcv hx.1)) (unique x (hsub hx) hfx)

theorem negative_derivative_endpoint_signs {f : ℝ → ℝ} {a b c d : ℝ}
    (hac : a < c) (hcb : c < b) (hcont : ContinuousOn f (Icc a b))
    (hz : f c = 0) (hd : HasDerivAt f d c) (hneg : d < 0)
    (unique : ∀ x ∈ Icc a b, f x = 0 → x = c) :
    0 < f a ∧ f b < 0 := by
  have h := positive_derivative_endpoint_signs hac hcb hcont.neg
    (by simp [hz]) hd.neg (neg_pos.mpr hneg)
    (fun x hx h => unique x hx (neg_eq_zero.mp h))
  exact ⟨neg_lt_zero.mp h.1, neg_pos.mp h.2⟩

noncomputable def side (value : ℝ) : ℤ := if 0 < value then 1 else 0

noncomputable def orientation (derivative : ℝ) : ℤ := if 0 < derivative then 1 else -1

theorem signed_crossing {f : ℝ → ℝ} {a b c d : ℝ}
    (hac : a < c) (hcb : c < b) (hcont : ContinuousOn f (Icc a b))
    (hz : f c = 0) (hd : HasDerivAt f d c) (hne : d ≠ 0)
    (unique : ∀ x ∈ Icc a b, f x = 0 → x = c) :
    orientation d = side (f b) - side (f a) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨ha, hb⟩ := negative_derivative_endpoint_signs hac hcb hcont hz hd hneg unique
    simp [side, orientation, ha, not_lt_of_gt hb, not_lt_of_gt hneg]
  · obtain ⟨ha, hb⟩ := positive_derivative_endpoint_signs hac hcb hcont hz hd hpos unique
    simp [side, orientation, not_lt_of_gt ha, hb, hpos]

theorem signed_crossing_sum {f : ℝ → ℝ} {ends zeros slopes : ℕ → ℝ} (n : ℕ)
    (cells : ∀ i < n, ends i < zeros i ∧ zeros i < ends (i + 1) ∧
      ContinuousOn f (Icc (ends i) (ends (i + 1))) ∧
      f (zeros i) = 0 ∧ HasDerivAt f (slopes i) (zeros i) ∧ slopes i ≠ 0 ∧
      ∀ x ∈ Icc (ends i) (ends (i + 1)), f x = 0 → x = zeros i) :
    ∑ i ∈ Finset.range n, orientation (slopes i) =
      side (f (ends n)) - side (f (ends 0)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hl, hr, hc, hz, hd, hn, hu⟩ := cells n (Nat.lt_succ_self n)
    rw [Finset.sum_range_succ,
      ih (fun i hi => cells i (Nat.lt_trans hi (Nat.lt_succ_self n))),
      signed_crossing hl hr hc hz hd hn hu]
    omega

/-- The derivative of height relative to a graph is the oriented area
of its tangent and the crossing path's velocity. -/
theorem graph_height_derivative {graph x y : ℝ → ℝ} {t p q s : ℝ}
    (hg : HasDerivAt graph s (x t)) (hx : HasDerivAt x p t)
    (hy : HasDerivAt y q t) :
    HasDerivAt (fun u => y u - graph (x u)) (q - s * p) t :=
  hy.sub (hg.comp t hx)

end StraightCrossing

#print axioms StraightCrossing.positive_derivative_endpoint_signs
#print axioms StraightCrossing.negative_derivative_endpoint_signs
#print axioms StraightCrossing.signed_crossing_sum
#print axioms StraightCrossing.graph_height_derivative
