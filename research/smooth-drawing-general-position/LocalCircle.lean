import Target
import ShortChords
import AnchoredRotation
import IndependentChords
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace LocalCircle

open Filter Set AnchoredRotation
open scoped Topology

noncomputable def squaredRadius (arc : ℝ → P30) (t : ℝ) : ℝ :=
  dot (arc t - arc 0) (arc t - arc 0)

theorem squaredRadius_zero (arc : ℝ → P30) : squaredRadius arc 0 = 0 := by
  simp [squaredRadius, dot]

theorem hasDerivAt_squaredRadius {arc : ℝ → P30} {velocity : P30} {t : ℝ}
    (h : HasDerivAt arc velocity t) :
    HasDerivAt (squaredRadius arc) (2 * dot (arc t - arc 0) velocity) t := by
  have ht : HasDerivAt (fun t => arc t - arc 0) velocity t := h.sub_const _
  have hx : HasDerivAt (fun t => (arc t - arc 0).1) velocity.1 t := by
    simpa using ht.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (arc t - arc 0).2) velocity.2 t := by
    simpa using ht.hasFDerivAt.snd.hasDerivAt
  convert (hx.mul hx).add (hy.mul hy) using 1
  · rfl
  · unfold dot
    ring

theorem dot_tendsto {α : Type*} {L : Filter α} {a b : α → P30} {u w : P30}
    (ha : Tendsto a L (𝓝 u)) (hb : Tendsto b L (𝓝 w)) :
    Tendsto (fun t => dot (a t) (b t)) L (𝓝 (dot u w)) :=
  (ha.fst_nhds.mul hb.fst_nhds).add (ha.snd_nhds.mul hb.snd_nhds)

theorem dot_smul_left (a : ℝ) (u w : P30) : dot (a • u) w = a * dot u w := by
  change a * u.1 * w.1 + a * u.2 * w.2 = a * (u.1 * w.1 + u.2 * w.2)
  ring

theorem squaredRadius_strictMono_near_zero {arc : ℝ → P30}
    (hsmooth : ContDiff ℝ 1 arc) (hregular : deriv arc 0 ≠ 0) :
    ∃ δ > 0, StrictMonoOn (squaredRadius arc) (Icc 0 δ) := by
  have hdiff := hsmooth.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
  have hchord : Tendsto (fun t : ℝ => t⁻¹ • (arc t - arc 0)) (𝓝[>] 0) (𝓝 (deriv arc 0)) := by
    simpa using (hdiff 0).hasDerivAt.tendsto_slope_zero_right
  have hvel : Tendsto (deriv arc) (𝓝[>] 0) (𝓝 (deriv arc 0)) :=
    (hsmooth.continuous_deriv (by norm_num)).continuousAt.continuousWithinAt
  have hpositive := (dot_tendsto hchord hvel).eventually_const_lt (dot_self_pos hregular)
  obtain ⟨δ, hδ, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hpositive
  refine ⟨δ, hδ, strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_⟩
  · exact fun t _ => (hasDerivAt_squaredRadius (hdiff t).hasDerivAt).continuousAt.continuousWithinAt
  · intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) δ := by simpa only [interior_Icc] using ht
    have hnormalized : 0 < dot (t⁻¹ • (arc t - arc 0)) (deriv arc t) := hnear ht'
    rw [dot_smul_left, mul_pos_iff_of_pos_left (inv_pos.mpr ht'.1)] at hnormalized
    rw [(hasDerivAt_squaredRadius (hdiff t).hasDerivAt).deriv]
    exact mul_pos (by norm_num) hnormalized


/-- Small squared radii have a unique positive parameter on a regular initial arc. -/
theorem exists_unique_small_radius {arc : ℝ → P30}
    (hsmooth : ContDiff ℝ 1 arc) (hregular : deriv arc 0 ≠ 0)
    (hinjective : InjOn arc (Icc 0 1)) {cutoff : ℝ} (hcutoff : 0 < cutoff) :
    ∃ ρ > 0, ∀ r ∈ Ioo (0 : ℝ) ρ,
      ∃ t ∈ Ioo (0 : ℝ) (min cutoff 1), squaredRadius arc t = r ∧
        ∀ u ∈ Icc (0 : ℝ) 1, squaredRadius arc u = r → u = t := by
  obtain ⟨δ, hδ, hmono⟩ := squaredRadius_strictMono_near_zero hsmooth hregular
  let upper := min (min δ cutoff) 1
  have hUpper : 0 < upper := lt_min (lt_min hδ hcutoff) zero_lt_one
  have hUpper_le_δ : upper ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hUpper_le_one : upper ≤ 1 := min_le_right _ _
  have hcontinuous : Continuous (squaredRadius arc) := by
    have hcont := hsmooth.continuous
    unfold squaredRadius dot
    fun_prop
  have hnonempty : (Icc upper (1 : ℝ)).Nonempty := Set.nonempty_Icc.mpr hUpper_le_one
  obtain ⟨argmin, hargmin, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hnonempty hcontinuous.continuousOn
  have hminPos : 0 < squaredRadius arc argmin := by
    have hparam : argmin ∈ Icc (0 : ℝ) 1 := ⟨hUpper.le.trans hargmin.1, hargmin.2⟩
    have hdistinct : argmin ≠ 0 := (hUpper.trans_le hargmin.1).ne'
    have hpoints : arc argmin ≠ arc 0 :=
      fun heq => hdistinct (hinjective hparam ⟨le_rfl, zero_le_one⟩ heq)
    exact dot_self_pos (sub_ne_zero.mpr hpoints)
  refine ⟨squaredRadius arc argmin, hminPos, ?_⟩
  intro r hr
  have hr_range : r ∈ Icc (squaredRadius arc 0) (squaredRadius arc upper) :=
    ⟨by simpa only [squaredRadius_zero] using hr.1.le,
      hr.2.le.trans (hmin ⟨le_rfl, hUpper_le_one⟩)⟩
  obtain ⟨t, ht, heq⟩ := intermediate_value_Icc hUpper.le hcontinuous.continuousOn hr_range
  have hsmall (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (hvalue : squaredRadius arc u = r) :
      u < upper := by
    by_contra! hlarge
    have hlow : squaredRadius arc argmin ≤ squaredRadius arc u := hmin ⟨hlarge, hu.2⟩
    rw [hvalue] at hlow
    exact hr.2.not_ge hlow
  have htPos : 0 < t := by
    refine lt_of_le_of_ne ht.1 ?_
    intro hz
    rw [← hz, squaredRadius_zero] at heq
    exact hr.1.ne' heq.symm
  have htSmall := hsmall t ⟨ht.1, ht.2.trans hUpper_le_one⟩ heq
  have hUpper_le_limit : upper ≤ min cutoff 1 := min_le_min (min_le_right _ _) le_rfl
  refine ⟨t, ⟨htPos, htSmall.trans_le hUpper_le_limit⟩, heq, ?_⟩
  intro u hu hvalue
  exact hmono.injOn ⟨hu.1, (hsmall u hu hvalue).le.trans hUpper_le_δ⟩
    ⟨ht.1, ht.2.trans hUpper_le_δ⟩ (hvalue.trans heq.symm)


open OutgoingTangents ShortChords IndependentChords SmoothCrossingData

variable {n m : ℕ} {points : Fin n → P30} {tail head : Fin m → Fin n}
variable {curves : Fin m → ℝ → P30}

theorem localArc_regular_smooth (h : drawing30 points tail head curves) (v : Fin n) (e : Fin m) :
    ContDiff ℝ 1 (localArc tail curves v e) ∧ deriv (localArc tail curves v e) 0 ≠ 0 := by
  have hcurve : ContDiff ℝ 1 (curves e) := (h.2.2.2.1 e).2.2.1.of_le (by simp)
  constructor
  · by_cases htail : tail e = v
    · have heq : localArc tail curves v e = curves e := by
        funext t
        simp [localArc, htail]
      exact heq.symm ▸ hcurve
    · have heq : localArc tail curves v e = curves e ∘ (fun t : ℝ => 1 - t) := by
        funext t
        simp [localArc, htail]
      exact heq.symm ▸ hcurve.comp (contDiff_const.sub contDiff_id)
  · rw [(localArc_hasDerivAt h v e).deriv]
    unfold outgoing
    have hsign : (if tail e = v then (1 : ℝ) else -1) ≠ 0 := by split <;> norm_num
    exact smul_ne_zero hsign ((h.2.2.2.1 e).2.2.2.2.1 _ (endpointTime_mem v e))

theorem localArc_injOn (h : drawing30 points tail head curves) (v : Fin n) (e : Fin m) :
    InjOn (localArc tail curves v e) (Icc 0 1) := by
  have hcurve := (h.2.2.2.1 e).2.2.2.1
  intro t ht u hu heq
  by_cases htail : tail e = v
  · apply hcurve ht hu
    simpa [localArc, htail] using heq
  · have hreverse {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) : 1 - w ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩
    have hr := hcurve (hreverse ht) (hreverse hu)
      (show curves e (1 - t) = curves e (1 - u) by simpa [localArc, htail] using heq)
    linarith

theorem localArc_center (h : drawing30 points tail head curves) {v : Fin n} {e : Fin m}
    (he : incident tail head v e) : localArc tail curves v e 0 = points v := by
  have hzero : localArc tail curves v e 0 = curves e (endpointTime tail v e) := by
    by_cases htail : tail e = v <;> simp [localArc, endpointTime, htail]
  exact hzero.trans (curve_endpoint h he)

/-- For a sufficiently small circle, every incident arc hits once, at a parameter below the cutoff. -/
theorem uniform_circle_hits (h : drawing30 points tail head curves) (v : Fin n)
    {cutoff : ℝ} (hcutoff : 0 < cutoff) :
    ∃ ρ > 0, ∀ r ∈ Ioo (0 : ℝ) ρ, ∃ time : Fin m → ℝ,
      ∀ e, incident tail head v e →
        time e ∈ Ioo (0 : ℝ) (min cutoff 1) ∧
        squaredRadius (localArc tail curves v e) (time e) = r ∧
        ∀ u ∈ Icc (0 : ℝ) 1, squaredRadius (localArc tail curves v e) u = r → u = time e := by
  classical
  let hits (r : ℝ) (e : Fin m) (t : ℝ) :=
    t ∈ Ioo (0 : ℝ) (min cutoff 1) ∧ squaredRadius (localArc tail curves v e) t = r ∧
      ∀ u ∈ Icc (0 : ℝ) 1, squaredRadius (localArc tail curves v e) u = r → u = t
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ e : Fin m, ∃ t : ℝ, hits r e t := by
    apply eventually_all.mpr
    intro e
    have hc := localArc_regular_smooth h v e
    obtain ⟨ρ, hρ, hhit⟩ := exists_unique_small_radius hc.1 hc.2 (localArc_injOn h v e) hcutoff
    exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨ρ, hρ, fun _ hr => hhit _ hr⟩
  obtain ⟨ρ, hρ, hhit⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  refine ⟨ρ, hρ, fun r hr => ?_⟩
  have hall : ∀ e : Fin m, ∃ t : ℝ, hits r e t := hhit hr
  exact ⟨fun e => Classical.choose (hall e), fun e _ => Classical.choose_spec (hall e)⟩


theorem anchor_ne_zero_of_det {a b : P30} (h : determinant a b ≠ 0) : a ≠ 0 := by
  intro hzero
  apply h
  simp [hzero, determinant]

/-- The unique hits on a common small circle give the outgoing tangent order. -/
theorem circle_hits_preserve_rotation (h : drawing30 points tail head curves) (v : Fin n) :
    ∃ ρ > 0, ∀ r ∈ Ioo (0 : ℝ) ρ, ∃ time : Fin m → ℝ,
      (∀ e, incident tail head v e →
        time e ∈ Ioo (0 : ℝ) 1 ∧
        squaredRadius (localArc tail curves v e) (time e) = r ∧
        ∀ u ∈ Icc (0 : ℝ) 1, squaredRadius (localArc tail curves v e) u = r → u = time e) ∧
      ∀ a b c, incident tail head v a → incident tail head v b → incident tail head v c →
        a ≠ b → a ≠ c → b ≠ c →
        (relativeAngle (chord tail curves v a (time a)) (chord tail curves v b (time b)) <
          relativeAngle (chord tail curves v a (time a)) (chord tail curves v c (time c)) ↔
        relativeAngle (outgoing tail curves v a) (outgoing tail curves v b) <
          relativeAngle (outgoing tail curves v a) (outgoing tail curves v c)) := by
  obtain ⟨δ, hδ, hsign⟩ := uniform_independent_chord_signs h v
  obtain ⟨ρ, hρ, hhits⟩ := uniform_circle_hits h v hδ
  refine ⟨ρ, hρ, fun r hr => ?_⟩
  obtain ⟨time, htime⟩ := hhits r hr
  refine ⟨time, ?_, ?_⟩
  · intro e he
    obtain ⟨he_time, he_radius, he_unique⟩ := htime e he
    exact ⟨⟨he_time.1, he_time.2.trans_le (min_le_right _ _)⟩, he_radius, he_unique⟩
  · intro a b c ha hb hc hab hac hbc
    have hsmall (e : Fin m) (he : incident tail head v e) : time e ∈ Ioo (0 : ℝ) δ :=
      ⟨(htime e he).1.1, (htime e he).1.2.trans_le (min_le_left _ _)⟩
    have hab_sign := hsign _ (hsmall a ha) _ (hsmall b hb) a b ha hb hab
    have hac_sign := hsign _ (hsmall a ha) _ (hsmall c hc) a c ha hc hac
    have hbc_sign := hsign _ (hsmall b hb) _ (hsmall c hc) b c hb hc hbc
    have htan_ab := outgoing_det_ne_zero h ha hb hab
    have htan_ac := outgoing_det_ne_zero h ha hc hac
    rw [← precedes_iff_relativeAngle_lt (anchor_ne_zero_of_det hab_sign.2) hab_sign.2 hac_sign.2,
      ← precedes_iff_relativeAngle_lt (anchor_ne_zero_of_det htan_ab) htan_ab htan_ac]
    exact precedes_congr hab_sign.1 hac_sign.1 hbc_sign.1

end LocalCircle

#print axioms LocalCircle.squaredRadius_strictMono_near_zero
#print axioms LocalCircle.exists_unique_small_radius
#print axioms LocalCircle.uniform_circle_hits
#print axioms LocalCircle.circle_hits_preserve_rotation
