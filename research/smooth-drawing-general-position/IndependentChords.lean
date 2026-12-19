import Target
import OutgoingTangents
import ShortChords
import AnchoredRotation
import Mathlib.Order.Filter.Prod

namespace IndependentChords

open Filter Set SmoothCrossingData OutgoingTangents ShortChords
open scoped Topology

variable {n m : ℕ} {points : Fin n → P30} {tail head : Fin m → Fin n}
variable {curves : Fin m → ℝ → P30}

theorem positive_det_smul_iff (a b : ℝ) (u w : P30) (ha : 0 < a) (hb : 0 < b) :
    0 < determinant (a • u) (b • w) ↔ 0 < determinant u w := by
  rw [det_smul, mul_pos_iff_of_pos_left (mul_pos ha hb)]

theorem negative_det_smul_iff (a b : ℝ) (u w : P30) (ha : 0 < a) (hb : 0 < b) :
    determinant (a • u) (b • w) < 0 ↔ determinant u w < 0 := by
  rw [det_smul]
  simpa only [smul_eq_mul] using
    (smul_neg_iff_of_pos_left (a := a * b) (b := determinant u w) (mul_pos ha hb))

theorem eventually_pair_sign (h : drawing30 points tail head curves) {v : Fin n} {e f : Fin m}
    (he : incident tail head v e) (hf : incident tail head v f) (hef : e ≠ f) :
    ∀ᶠ t : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0),
      (0 < determinant (chord tail curves v e t.1) (chord tail curves v f t.2) ↔
        0 < determinant (outgoing tail curves v e) (outgoing tail curves v f)) ∧
      determinant (chord tail curves v e t.1) (chord tail curves v f t.2) ≠ 0 := by
  have hx := (normalized_chord_tendsto h v e).comp (tendsto_fst (g := 𝓝[>] (0 : ℝ)))
  have hy := (normalized_chord_tendsto h v f).comp (tendsto_snd (f := 𝓝[>] (0 : ℝ)))
  have hlim := determinant_tendsto hx hy
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hpos_fst : ∀ᶠ t : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), 0 < t.1 :=
    tendsto_fst.eventually hpos
  have hpos_snd : ∀ᶠ t : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), 0 < t.2 :=
    tendsto_snd.eventually hpos
  rcases lt_or_gt_of_ne (outgoing_det_ne_zero h he hf hef) with hneg | hpos_limit
  · filter_upwards [hpos_fst, hpos_snd, hlim.eventually_lt_const hneg] with t ht₁ ht₂ hd
    have hc := (negative_det_smul_iff _ _ _ _ (inv_pos.mpr ht₁) (inv_pos.mpr ht₂)).mp hd
    exact ⟨iff_of_false (not_lt_of_ge hc.le) (not_lt_of_ge hneg.le), ne_of_lt hc⟩
  · filter_upwards [hpos_fst, hpos_snd, hlim.eventually_const_lt hpos_limit] with t ht₁ ht₂ hd
    have hc := (positive_det_smul_iff _ _ _ _ (inv_pos.mpr ht₁) (inv_pos.mpr ht₂)).mp hd
    exact ⟨iff_of_true hc hpos_limit, ne_of_gt hc⟩

theorem uniform_independent_chord_signs (h : drawing30 points tail head curves) (v : Fin n) :
    ∃ δ > 0, ∀ x ∈ Ioo (0 : ℝ) δ, ∀ y ∈ Ioo (0 : ℝ) δ, ∀ e f : Fin m,
      incident tail head v e → incident tail head v f → e ≠ f →
      (0 < determinant (chord tail curves v e x) (chord tail curves v f y) ↔
        0 < determinant (outgoing tail curves v e) (outgoing tail curves v f)) ∧
      determinant (chord tail curves v e x) (chord tail curves v f y) ≠ 0 := by
  classical
  let condition (t : ℝ × ℝ) (e f : Fin m) :=
    incident tail head v e → incident tail head v f → e ≠ f →
      (0 < determinant (chord tail curves v e t.1) (chord tail curves v f t.2) ↔
        0 < determinant (outgoing tail curves v e) (outgoing tail curves v f)) ∧
      determinant (chord tail curves v e t.1) (chord tail curves v f t.2) ≠ 0
  have hev : ∀ᶠ t : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ e f, condition t e f := by
    refine eventually_all.mpr (fun e => eventually_all.mpr (fun f => ?_))
    by_cases hinc : incident tail head v e ∧ incident tail head v f ∧ e ≠ f
    · exact (eventually_pair_sign h hinc.1 hinc.2.1 hinc.2.2).mono (fun _ hd _ _ _ => hd)
    · exact Eventually.of_forall (fun _ he hf hef => False.elim (hinc ⟨he, hf, hef⟩))
  obtain ⟨left, hleft, right, hright, hrect⟩ := mem_prod_iff.mp hev
  obtain ⟨a, ha, hsubLeft⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hleft
  obtain ⟨b, hb, hsubRight⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro x hx y hy
  have hxy : (x, y) ∈ left ×ˢ right :=
    ⟨hsubLeft ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩,
      hsubRight ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩⟩
  exact hrect hxy

end IndependentChords

#print axioms IndependentChords.uniform_independent_chord_signs
