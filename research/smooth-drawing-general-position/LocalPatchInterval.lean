import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace LocalPatchInterval

/-- The boundary of a narrow horizontal strip cuts a strictly monotone
parametrization at two endpoints. The strip itself has exactly the
interior of that parameter interval as its preimage within the chart. -/
theorem strictMono_interval {x : ℝ → ℝ} {l a u r : ℝ}
    (ha : a ∈ Ioo l u) (hzero : x a = 0) (hr : 0 < r)
    (hl : x l < -r) (hu : r < x u) (hc : ContinuousOn x (Icc l u))
    (hm : StrictMonoOn x (Icc l u)) :
    ∃ L U, L ∈ Ioo l a ∧ U ∈ Ioo a u ∧ x L = -r ∧ x U = r ∧
      (∀ t ∈ Icc l u, t ∈ Ioo L U ↔ x t ∈ Ioo (-r) r) ∧
      (∀ z ∈ Ioo (-r) r, ∃ t ∈ Ioo L U, x t = z) := by
  have hlu := ha.1.le.trans ha.2.le
  have hLeft : Icc l a ⊆ Icc l u := fun t ht => ⟨ht.1,ht.2.trans ha.2.le⟩
  have hRight : Icc a u ⊆ Icc l u := fun t ht => ⟨ha.1.le.trans ht.1,ht.2⟩
  have hNeg : -r ∈ Icc (x l) (x a) := ⟨hl.le, by rw [hzero]; linarith⟩
  have hPos : r ∈ Icc (x a) (x u) := ⟨by rw [hzero]; exact hr.le, hu.le⟩
  obtain ⟨L,hL,hxL⟩ := intermediate_value_Icc ha.1.le (hc.mono hLeft) hNeg
  obtain ⟨U,hU,hxU⟩ := intermediate_value_Icc ha.2.le (hc.mono hRight) hPos
  have hLint : L ∈ Ioo l a := by
    refine ⟨lt_of_le_of_ne hL.1 ?_,lt_of_le_of_ne hL.2 ?_⟩
    · intro he; rw [← he] at hxL; linarith
    · intro he; rw [he,hzero] at hxL; linarith
  have hUint : U ∈ Ioo a u := by
    refine ⟨lt_of_le_of_ne hU.1 ?_,lt_of_le_of_ne hU.2 ?_⟩
    · intro he; rw [← he,hzero] at hxU; linarith
    · intro he; rw [he] at hxU; linarith
  have hPre (t : ℝ) (ht : t ∈ Icc l u) : t ∈ Ioo L U ↔ x t ∈ Ioo (-r) r := by
    rw [← hxL, ← hxU]
    exact and_congr (hm.lt_iff_lt (hLeft hL) ht).symm (hm.lt_iff_lt ht (hRight hU)).symm
  refine ⟨L,U,hLint,hUint,hxL,hxU,hPre,?_⟩
  intro z hz
  have hLU := hLint.2.le.trans hUint.1.le
  have hSub : Icc L U ⊆ Icc l u :=
    fun t ht => ⟨hL.1.trans ht.1,ht.2.trans hU.2⟩
  have hz' : z ∈ Icc (x L) (x U) := by rw [hxL,hxU]; exact ⟨hz.1.le,hz.2.le⟩
  obtain ⟨t,ht,hxt⟩ := intermediate_value_Icc hLU (hc.mono hSub) hz'
  exact ⟨t,(hPre t (hSub ht)).2 (hxt ▸ hz),hxt⟩

/-- A smooth coordinate with nonzero derivative is strictly monotone or
strictly antitone on a closed interval of arbitrarily small radius. -/
theorem monotone_nhds {x : ℝ → ℝ} {a limit : ℝ}
    (hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x) (hn : deriv x a ≠ 0)
    (hlimit : 0 < limit) :
    ∃ d > 0, d < limit ∧
      (∀ t ∈ Icc (a-d) (a+d), deriv x t ≠ 0) ∧
      (StrictMonoOn x (Icc (a-d) (a+d)) ∨ StrictAntiOn x (Icc (a-d) (a+d))) := by
  let positive := deriv x a > 0
  have hCont : Continuous (deriv x) := hx.continuous_deriv (by norm_num)
  have hSign : ∀ᶠ t in 𝓝 a, (positive ∧ 0 < deriv x t) ∨ (¬positive ∧ deriv x t < 0) := by
    by_cases h : positive
    · have hh := hCont.continuousAt.tendsto.eventually (eventually_gt_nhds h)
      exact hh.mono (fun _ ht => Or.inl ⟨h,ht⟩)
    · have h' : deriv x a < 0 := lt_of_le_of_ne (le_of_not_gt h) hn
      have hh := hCont.continuousAt.tendsto.eventually (eventually_lt_nhds h')
      exact hh.mono (fun _ ht => Or.inr ⟨h,ht⟩)
  obtain ⟨e,he,hWindow⟩ := Metric.eventually_nhds_iff_ball.mp hSign
  let d := min (e/2) (limit/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hd' : d < limit := (min_le_right _ _).trans_lt (by linarith)
  have hdE : d < e := (min_le_left _ _).trans_lt (by linarith)
  have hWindow' (t : ℝ) (ht : t ∈ Icc (a-d) (a+d)) :
      (positive ∧ 0 < deriv x t) ∨ (¬positive ∧ deriv x t < 0) := by
    apply hWindow t
    rw [Metric.mem_ball,Real.dist_eq]
    exact (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩).trans_lt hdE
  refine ⟨d,hd,hd',fun t ht => ?_,?_⟩
  · rcases hWindow' t ht with h | h
    · exact h.2.ne'
    · exact h.2.ne
  · by_cases h : positive
    · apply Or.inl
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hx.continuous.continuousOn
      intro t ht
      exact ((hWindow' t (interior_subset ht)).resolve_right (fun hh => hh.1 h)).2
    · apply Or.inr
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hx.continuous.continuousOn
      intro t ht
      exact ((hWindow' t (interior_subset ht)).resolve_left (fun hh => h hh.1)).2

/-- Both orientations cut the same parameter strip with opposite endpoint
values. All sufficiently small radii are available in a fixed chart. -/
theorem strip_intervals {x : ℝ → ℝ} {l a u : ℝ}
    (ha : a ∈ Ioo l u) (hzero : x a = 0) (hc : ContinuousOn x (Icc l u))
    (hm : StrictMonoOn x (Icc l u) ∨ StrictAntiOn x (Icc l u)) :
    ∃ limit > 0, ∀ r ∈ Ioo (0 : ℝ) limit, ∃ L U,
      L ∈ Ioo l a ∧ U ∈ Ioo a u ∧ |x L| = r ∧ |x U| = r ∧
      (∀ t ∈ Icc l u, t ∈ Ioo L U ↔ x t ∈ Ioo (-r) r) ∧
      (∀ z ∈ Ioo (-r) r, ∃ t ∈ Ioo L U, x t = z) := by
  have hl : l ∈ Icc l u := ⟨le_rfl,ha.1.le.trans ha.2.le⟩
  have hA : a ∈ Icc l u := ⟨ha.1.le,ha.2.le⟩
  have hu : u ∈ Icc l u := ⟨ha.1.le.trans ha.2.le,le_rfl⟩
  rcases hm with hUp | hDown
  · have hL : x l < 0 := (hUp hl hA ha.1).trans_eq hzero
    have hU : 0 < x u := hzero ▸ hUp hA hu ha.2
    refine ⟨min (-x l) (x u),lt_min (neg_pos.mpr hL) hU,?_⟩
    intro r hr
    have hrL := hr.2.trans_le (min_le_left (-x l) (x u))
    have hrU := hr.2.trans_le (min_le_right (-x l) (x u))
    obtain ⟨L,U,hL,hU,hxL,hxU,hI,hC⟩ :=
      strictMono_interval ha hzero hr.1 (by linarith) hrU hc hUp
    exact ⟨L,U,hL,hU,by rw [hxL,abs_neg,abs_of_pos hr.1],
      by rw [hxU,abs_of_pos hr.1],hI,hC⟩
  · have hL : 0 < x l := hzero ▸ hDown hl hA ha.1
    have hU : x u < 0 := (hDown hA hu ha.2).trans_eq hzero
    refine ⟨min (x l) (-x u),lt_min hL (neg_pos.mpr hU),?_⟩
    intro r hr
    have hrL := hr.2.trans_le (min_le_left (x l) (-x u))
    have hrU := hr.2.trans_le (min_le_right (x l) (-x u))
    have hNegMono : StrictMonoOn (fun t => -x t) (Icc l u) :=
      fun _ ht _ hv hlt => neg_lt_neg (hDown ht hv hlt)
    have hUpper : r < (fun t => -x t) u := hrU
    have hLower : (fun t => -x t) l < -r := neg_lt_neg hrL
    obtain ⟨L,U,hL,hU,hxL,hxU,hI,hC⟩ :=
      strictMono_interval ha (by simp [hzero]) hr.1 hLower hUpper hc.neg hNegMono
    have hFlip (z : ℝ) : -z ∈ Ioo (-r) r ↔ z ∈ Ioo (-r) r := by
      constructor <;> intro h <;> exact ⟨by linarith [h.2],by linarith [h.1]⟩
    refine ⟨L,U,hL,hU,?_,?_,fun t ht => (hI t ht).trans (hFlip (x t)),?_⟩
    · have h : -x L = -r := hxL
      rw [← abs_neg (x L), h, abs_neg, abs_of_pos hr.1]
    · have h : -x U = r := hxU
      rw [← abs_neg (x U), h, abs_of_pos hr.1]
    · intro z hz
      obtain ⟨t,ht,hxt⟩ := hC (-z) ((hFlip z).mpr hz)
      exact ⟨t,ht,neg_inj.mp hxt⟩

end LocalPatchInterval

#print axioms LocalPatchInterval.strictMono_interval
#print axioms LocalPatchInterval.monotone_nhds
#print axioms LocalPatchInterval.strip_intervals
