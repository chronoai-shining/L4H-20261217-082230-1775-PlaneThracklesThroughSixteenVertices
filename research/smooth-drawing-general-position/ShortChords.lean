import Target
import SmoothCrossingData
import OutgoingTangents
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp

namespace ShortChords

open Filter Set SmoothCrossingData OutgoingTangents
open scoped Topology

variable {n m : ℕ} {points : Fin n → P30} {tail head : Fin m → Fin n}
variable {curves : Fin m → ℝ → P30}

noncomputable def localArc (tail : Fin m → Fin n) (curves : Fin m → ℝ → P30)
    (v : Fin n) (e : Fin m) (t : ℝ) : P30 :=
  curves e (if tail e = v then t else 1 - t)

noncomputable def chord (tail : Fin m → Fin n) (curves : Fin m → ℝ → P30)
    (v : Fin n) (e : Fin m) (t : ℝ) : P30 :=
  localArc tail curves v e t - localArc tail curves v e 0

theorem localArc_hasDerivAt (h : drawing30 points tail head curves) (v : Fin n) (e : Fin m) :
    HasDerivAt (localArc tail curves v e) (outgoing tail curves v e) 0 := by
  have hdiff : Differentiable ℝ (curves e) := (h.2.2.2.1 e).2.2.1.differentiable (by simp)
  by_cases ht : tail e = v
  · have hlocal : localArc tail curves v e = curves e := by
      funext t
      simp only [localArc, ite_eq_left ht]
    rw [hlocal]
    simpa only [outgoing, endpointTime, ite_eq_left ht, one_smul] using (hdiff 0).hasDerivAt
  · have hrev : HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 :=
      (hasDerivAt_id (0 : ℝ)).const_sub 1
    have hedge : HasDerivAt (curves e) (deriv (curves e) 1) ((fun t : ℝ => 1 - t) 0) := by
      simpa only [sub_zero] using (hdiff 1).hasDerivAt
    have hlocal : localArc tail curves v e = curves e ∘ (fun t : ℝ => 1 - t) := by
      funext t
      simp only [localArc, ite_eq_right ht, Function.comp_apply]
    rw [hlocal]
    simpa only [outgoing, endpointTime, ite_eq_right ht] using hedge.scomp 0 hrev

theorem normalized_chord_tendsto (h : drawing30 points tail head curves) (v : Fin n) (e : Fin m) :
    Tendsto (fun t : ℝ => t⁻¹ • chord tail curves v e t) (𝓝[>] 0) (𝓝 (outgoing tail curves v e)) := by
  simpa [chord] using (localArc_hasDerivAt h v e).tendsto_slope_zero_right

theorem determinant_tendsto {α : Type*} {l : Filter α} {x y : α → P30} {u w : P30}
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 w)) :
    Tendsto (fun t => determinant (x t) (y t)) l (𝓝 (determinant u w)) := by
  exact (hx.fst_nhds.mul hy.snd_nhds).sub (hx.snd_nhds.mul hy.fst_nhds)

theorem eventually_pair_sign (h : drawing30 points tail head curves)
    {v : Fin n} {e f : Fin m} (he : incident tail head v e) (hf : incident tail head v f)
    (hef : e ≠ f) :
    ∀ᶠ t : ℝ in 𝓝[>] 0,
      (0 < determinant (chord tail curves v e t) (chord tail curves v f t) ↔
        0 < determinant (outgoing tail curves v e) (outgoing tail curves v f)) ∧
      determinant (chord tail curves v e t) (chord tail curves v f t) ≠ 0 := by
  have hlim := determinant_tendsto (normalized_chord_tendsto h v e) (normalized_chord_tendsto h v f)
  have hnonzero := outgoing_det_ne_zero h he hf hef
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hnormal (t : ℝ) (ht : 0 < t) :
      0 < determinant (t⁻¹ • chord tail curves v e t) (t⁻¹ • chord tail curves v f t) ↔
        0 < determinant (chord tail curves v e t) (chord tail curves v f t) := by
    rw [det_smul, mul_pos_iff_of_pos_left (mul_pos (inv_pos.mpr ht) (inv_pos.mpr ht))]
  have hnormal_neg (t : ℝ) (ht : 0 < t) :
      determinant (t⁻¹ • chord tail curves v e t) (t⁻¹ • chord tail curves v f t) < 0 ↔
        determinant (chord tail curves v e t) (chord tail curves v f t) < 0 := by
    rw [det_smul]
    simpa only [smul_eq_mul] using
      (smul_neg_iff_of_pos_left (a := t⁻¹ * t⁻¹)
        (b := determinant (chord tail curves v e t) (chord tail curves v f t))
        (mul_pos (inv_pos.mpr ht) (inv_pos.mpr ht)))
  rcases lt_or_gt_of_ne hnonzero with hnegative | hpositive_limit
  · filter_upwards [hpositive, hlim.eventually_lt_const hnegative] with t ht hd
    have hd' := (hnormal_neg t ht).mp hd
    exact ⟨iff_of_false (not_lt_of_ge hd'.le) (not_lt_of_ge hnegative.le), ne_of_lt hd'⟩
  · filter_upwards [hpositive, hlim.eventually_const_lt hpositive_limit] with t ht hd
    have hd' := (hnormal t ht).mp hd
    exact ⟨iff_of_true hd' hpositive_limit, ne_of_gt hd'⟩

theorem uniform_short_chord_signs (h : drawing30 points tail head curves) (v : Fin n) :
    ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, ∀ e f : Fin m,
      incident tail head v e → incident tail head v f → e ≠ f →
      (0 < determinant (chord tail curves v e t) (chord tail curves v f t) ↔
        0 < determinant (outgoing tail curves v e) (outgoing tail curves v f)) ∧
      determinant (chord tail curves v e t) (chord tail curves v f t) ≠ 0 := by
  classical
  let property (t : ℝ) (e f : Fin m) := incident tail head v e → incident tail head v f → e ≠ f →
    (0 < determinant (chord tail curves v e t) (chord tail curves v f t) ↔
      0 < determinant (outgoing tail curves v e) (outgoing tail curves v f)) ∧
    determinant (chord tail curves v e t) (chord tail curves v f t) ≠ 0
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e f : Fin m, property t e f := by
    refine eventually_all.2 (fun e => eventually_all.2 (fun f => ?_))
    by_cases hinc : incident tail head v e ∧ incident tail head v f ∧ e ≠ f
    · exact (eventually_pair_sign h hinc.1 hinc.2.1 hinc.2.2).mono (fun _ hd _ _ _ => hd)
    · exact Eventually.of_forall (fun _ he hf hef => False.elim (hinc ⟨he, hf, hef⟩))
  obtain ⟨δ, hδ, hin⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  exact ⟨δ, hδ, fun _ ht => hin ht⟩

end ShortChords

#print axioms ShortChords.localArc_hasDerivAt
#print axioms ShortChords.uniform_short_chord_signs
