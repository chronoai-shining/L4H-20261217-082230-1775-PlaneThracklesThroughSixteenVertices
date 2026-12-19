import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators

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

theorem same_side_of_zero_free {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Icc a b, f t ≠ 0) : side (f b) = side (f a) := by
  by_cases ha : 0 < f a <;> by_cases hb : 0 < f b
  · simp [side, ha, hb]
  · obtain ⟨x, hx, hz⟩ := intermediate_value_Icc' hab hf ⟨le_of_not_gt hb, ha.le⟩
    exact (h x hx hz).elim
  · obtain ⟨x, hx, hz⟩ := intermediate_value_Icc hab hf ⟨le_of_not_gt ha, hb.le⟩
    exact (h x hx hz).elim
  · simp [side, ha, hb]

/-- A finite ordered list of all transverse zeros determines the endpoint
side difference. The intervals around the zeros can be chosen by midpoints. -/
theorem signed_crossings_of_ordered_zeros {f : ℝ → ℝ} {a b : ℝ}
    {zeros slopes : ℕ → ℝ} (n : ℕ)
    (hab : a ≤ b) (continuous : ContinuousOn f (Icc a b))
    (ordered : ∀ i j, i < j → j < n → zeros i < zeros j)
    (crosses : ∀ i < n, a < zeros i ∧ zeros i < b ∧ f (zeros i) = 0 ∧
      HasDerivAt f (slopes i) (zeros i) ∧ slopes i ≠ 0)
    (complete : ∀ x ∈ Icc a b, f x = 0 → ∃ i < n, x = zeros i) :
    ∑ i ∈ Finset.range n, orientation (slopes i) = side (f b) - side (f a) := by
  by_cases hn : n = 0
  · subst n
    have hs := same_side_of_zero_free hab continuous fun t ht hz => by
      obtain ⟨i, hi, _⟩ := complete t ht hz
      omega
    simp [hs]
  let cut (i : ℕ) := if i = 0 then a else if i = n then b else (zeros (i - 1) + zeros i) / 2
  have cut_start : cut 0 = a := by simp [cut]
  have cut_end : cut n = b := by simp [cut, hn]
  have cut_mem (i : ℕ) (hi : i ≤ n) : cut i ∈ Icc a b := by
    by_cases hi0 : i = 0
    · simpa [hi0, cut_start] using left_mem_Icc.mpr hab
    by_cases hin : i = n
    · simpa [hin, cut_end] using right_mem_Icc.mpr hab
    have h1 := crosses (i - 1) (by omega)
    have h2 := crosses i (by omega)
    simp only [cut, ite_eq_right hi0, ite_eq_right hin, mem_Icc]
    exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2.1, h2.2.1]⟩
  have cut_before (i : ℕ) (hi : i < n) : cut i < zeros i := by
    by_cases hi0 : i = 0
    · simpa [hi0, cut_start] using (crosses i hi).1
    simp [cut, hi0, ne_of_lt hi]
    linarith [ordered (i - 1) i (by omega) hi]
  have cut_after (i : ℕ) (hi : i < n) : zeros i < cut (i + 1) := by
    by_cases hin : i + 1 = n
    · simpa [hin, cut_end] using (crosses i hi).2.1
    simp [cut, hin]
    linarith [ordered i (i + 1) (by omega) (by omega)]
  have cells (i : ℕ) (hi : i < n) :
      cut i < zeros i ∧ zeros i < cut (i + 1) ∧
        ContinuousOn f (Icc (cut i) (cut (i + 1))) ∧ f (zeros i) = 0 ∧
        HasDerivAt f (slopes i) (zeros i) ∧ slopes i ≠ 0 ∧
        ∀ x ∈ Icc (cut i) (cut (i + 1)), f x = 0 → x = zeros i := by
    have included : Icc (cut i) (cut (i + 1)) ⊆ Icc a b :=
      Icc_subset_Icc (cut_mem i hi.le).1 (cut_mem (i + 1) (by omega)).2
    obtain ⟨_, _, hz, hd, hs⟩ := crosses i hi
    refine ⟨cut_before i hi, cut_after i hi, continuous.mono included, hz, hd, hs, ?_⟩
    intro x hx hf
    obtain ⟨j, hj, rfl⟩ := complete x (included hx) hf
    rcases lt_trichotomy j i with hji | hji | hij
    · have hjnext := cut_after j hj
      have hmid : zeros j ≤ zeros (i - 1) := by
        rcases lt_or_eq_of_le (show j ≤ i - 1 by omega) with hjlt | hjeq
        · exact (ordered j (i - 1) hjlt (by omega)).le
        · exact le_of_eq (congrArg zeros hjeq)
      have hd := ordered (i - 1) i (by omega) hi
      simp only [cut, ite_eq_right (show i ≠ 0 by omega), ite_eq_right (ne_of_lt hi)] at hx
      exact False.elim (by linarith [hx.1])
    · exact congrArg zeros hji
    · have hmid : zeros (i + 1) ≤ zeros j := by
        rcases lt_or_eq_of_le (show i + 1 ≤ j by omega) with hilt | hieq
        · exact (ordered (i + 1) j hilt hj).le
        · exact le_of_eq (congrArg zeros hieq)
      have hd := ordered i (i + 1) (by omega) (by omega)
      simp only [cut, ite_eq_right (show i + 1 ≠ 0 by omega),
        ite_eq_right (show i + 1 ≠ n by omega), Nat.add_sub_cancel] at hx
      exact False.elim (by linarith [hx.2])
  simpa [cut_start, cut_end] using signed_crossing_sum n cells

theorem signed_crossings_of_finset {f derivative : ℝ → ℝ} {a b : ℝ}
    (s : Finset ℝ) (hab : a ≤ b) (continuous : ContinuousOn f (Icc a b))
    (crosses : ∀ x ∈ s, a < x ∧ x < b ∧ f x = 0 ∧
      HasDerivAt f (derivative x) x ∧ derivative x ≠ 0)
    (complete : ∀ x ∈ Icc a b, f x = 0 → x ∈ s) :
    ∑ x ∈ s, orientation (derivative x) = side (f b) - side (f a) := by
  classical
  let enumeration := s.orderIsoOfFin rfl
  let roots (i : ℕ) : ℝ := if hi : i < s.card then ↑(enumeration ⟨i, hi⟩) else a
  have roots_eq (i : Fin s.card) : roots i = ↑(enumeration i) := by
    simp [roots, i.isLt]
  have hordered (i j : ℕ) (hij : i < j) (hj : j < s.card) : roots i < roots j := by
    let ii : Fin s.card := ⟨i, hij.trans hj⟩
    let jj : Fin s.card := ⟨j, hj⟩
    change roots ii < roots jj
    rw [roots_eq, roots_eq]
    exact enumeration.strictMono (show ii < jj from hij)
  have hcrosses (i : ℕ) (hi : i < s.card) : a < roots i ∧ roots i < b ∧
      f (roots i) = 0 ∧ HasDerivAt f (derivative (roots i)) (roots i) ∧
      derivative (roots i) ≠ 0 := by
    let ii : Fin s.card := ⟨i, hi⟩
    change a < roots ii ∧ roots ii < b ∧ f (roots ii) = 0 ∧
      HasDerivAt f (derivative (roots ii)) (roots ii) ∧ derivative (roots ii) ≠ 0
    rw [roots_eq]
    exact crosses _ (enumeration ii).property
  have hcomplete (x : ℝ) (hx : x ∈ Icc a b) (hz : f x = 0) :
      ∃ i < s.card, x = roots i := by
    let y : s := ⟨x, complete x hx hz⟩
    let i := enumeration.symm y
    refine ⟨i, i.isLt, ?_⟩
    rw [roots_eq, enumeration.apply_symm_apply]
  calc
    (∑ x ∈ s, orientation (derivative x)) =
        ∑ x : s, orientation (derivative x) := by
      rw [← Finset.attach_eq_univ]
      exact (Finset.sum_attach s (fun x : ℝ => orientation (derivative x))).symm
    _ = ∑ i : Fin s.card, orientation (derivative (enumeration i)) :=
      (Equiv.sum_comp enumeration.toEquiv fun x => orientation (derivative x)).symm
    _ = ∑ i ∈ Finset.range s.card, orientation (derivative (roots i)) := by
      simp_rw [← roots_eq]
      exact Fin.sum_univ_eq_sum_range (fun i => orientation (derivative (roots i))) s.card
    _ = side (f b) - side (f a) :=
      signed_crossings_of_ordered_zeros s.card hab continuous hordered hcrosses hcomplete

end StraightCrossing

#print axioms StraightCrossing.positive_derivative_endpoint_signs
#print axioms StraightCrossing.negative_derivative_endpoint_signs
#print axioms StraightCrossing.signed_crossing_sum
#print axioms StraightCrossing.graph_height_derivative
#print axioms StraightCrossing.signed_crossings_of_ordered_zeros
#print axioms StraightCrossing.signed_crossings_of_finset
