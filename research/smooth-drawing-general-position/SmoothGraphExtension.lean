import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

open Filter Set
open scoped Topology

namespace SmoothGraphExtension

/-- If a graph function is smooth on a neighborhood, a bump extends its germ to a
globally smooth function. -/
theorem exists_extension {f : ℝ → ℝ} {c : ℝ}
    (h : ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f z) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧ g =ᶠ[𝓝 c] f := by
  obtain ⟨R, hR, hSmooth⟩ := Metric.eventually_nhds_iff_ball.mp h
  let bump : ContDiffBump c := ⟨R/4, R/2, by positivity, by linarith⟩
  let g (x : ℝ) := bump x * f x
  have hBump : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump : ℝ → ℝ) := bump.contDiff
  refine ⟨g, contDiff_iff_contDiffAt.2 ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Metric.ball c R
    · exact hBump.contDiffAt.mul (hSmooth x hx)
    · have hZero : x ∉ tsupport (bump : ℝ → ℝ) := by
        rw [bump.tsupport_eq]
        intro hb
        apply hx
        exact Metric.mem_ball.2 ((Metric.mem_closedBall.1 hb).trans_lt (by
          change R / 2 < R
          linarith))
      have hVan := notMem_tsupport_iff_eventuallyEq.mp hZero
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hVan] with z hz
      simp [g, hz]
  · filter_upwards [Metric.ball_mem_nhds c (show 0 < R/4 by positivity)] with x hx
    have hone : bump x = 1 := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp [g, hone]

/-- A smooth parametrized arc with nonzero horizontal derivative has a graph
whose function can be taken globally smooth. The local inverse need only be
smooth near the crossing. -/
theorem exists_global_graph {x y : ℝ → ℝ} {a dx dy : ℝ}
    (hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x)
    (hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y)
    (hdx : HasDerivAt x dx a) (hdy : HasDerivAt y dy a) (hn : dx ≠ 0) :
    ∃ g u : ℝ → ℝ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (x a) ∧
      u (x a) = a ∧ g (x a) = y a ∧ HasDerivAt g (dy/dx) (x a) ∧
      (∀ᶠ t in 𝓝 a, u (x t) = t ∧ g (x t) = y t) ∧
      (∀ᶠ z in 𝓝 (x a), x (u z) = z ∧ g z = y (u z)) := by
  let φ := hx.contDiffAt.toOpenPartialHomeomorph x (hdx.hasFDerivAt_equiv hn) (by simp)
  let u : ℝ → ℝ := φ.symm
  have hφ : (φ : ℝ → ℝ) = x := rfl
  have ha : a ∈ φ.source :=
    hx.contDiffAt.mem_toOpenPartialHomeomorph_source (hdx.hasFDerivAt_equiv hn) (by simp)
  have hxa : x a ∈ φ.target := φ.map_source ha
  have hu₀ : u (x a) = a := φ.left_inv ha
  have huCont : ContinuousAt u (x a) := φ.continuousAt_symm hxa
  have hDxCont : Continuous (deriv x) := hx.continuous_deriv (by norm_num)
  have hNonzero : ∀ᶠ t in 𝓝 a, deriv x t ≠ 0 :=
    hDxCont.continuousAt.eventually_ne (by rwa [hdx.deriv])
  have hUTarget : ∀ᶠ z in 𝓝 (x a), z ∈ φ.target := φ.open_target.eventually_mem hxa
  have hUNonzero : ∀ᶠ z in 𝓝 (x a), deriv x (u z) ≠ 0 :=
    huCont.tendsto.eventually (by simpa only [hu₀] using hNonzero)
  have hUSmooth : ∀ᶠ z in 𝓝 (x a), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u z := by
    filter_upwards [hUTarget, hUNonzero] with z hz hd
    apply φ.contDiffAt_symm_deriv hd hz
    · rw [hφ]
      exact (hx.differentiable (by simp) (u z)).hasDerivAt
    · rw [hφ]
      exact hx.contDiffAt
  have hYSmooth : ∀ᶠ z in 𝓝 (x a), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (y ∘ u) z :=
    hUSmooth.mono (fun z hz => hy.contDiffAt.comp z hz)
  obtain ⟨g,hg,hEq⟩ := exists_extension hYSmooth
  have hDu : HasDerivAt u dx⁻¹ (x a) :=
    φ.hasDerivAt_symm hxa hn (by simpa only [hφ, show φ.symm (x a) = a from hu₀] using hdx)
  have hDY : HasDerivAt y dy (u (x a)) := by simpa only [hu₀] using hdy
  have hG : HasDerivAt g (dy/dx) (x a) :=
    (by simpa [div_eq_mul_inv] using hDY.comp (x a) hDu : HasDerivAt (y ∘ u) (dy/dx) (x a)).congr_of_eventuallyEq hEq
  refine ⟨g,u,hg,hUSmooth.self_of_nhds,hu₀,?_,hG,?_,?_⟩
  · simpa [Function.comp_def, hu₀] using hEq.self_of_nhds
  · filter_upwards [φ.eventually_left_inverse ha, hx.continuous.continuousAt.tendsto.eventually hEq] with t ht hg'
    exact ⟨ht, by simpa [Function.comp_def, show u (x t) = t from ht] using hg'⟩
  · filter_upwards [φ.eventually_right_inverse hxa, hEq] with z hz hg'
    exact ⟨hz,hg'⟩

end SmoothGraphExtension

#print axioms SmoothGraphExtension.exists_extension
#print axioms SmoothGraphExtension.exists_global_graph
