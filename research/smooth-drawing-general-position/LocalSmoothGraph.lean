import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

open Filter
open scoped Topology ENNReal

namespace LocalSmoothGraph

/-- A smooth arc is locally the graph of a smooth function when its horizontal
derivative is nonzero. The two local identities identify the graph and arc
as the same germ in both directions. -/
theorem exists_graph {x y : ℝ → ℝ} {a dx dy : ℝ}
    (hx : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x a) (hy : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y a)
    (hdx : HasDerivAt x dx a) (hdy : HasDerivAt y dy a) (hn : dx ≠ 0) :
    ∃ g u : ℝ → ℝ,
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g (x a) ∧ ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (x a) ∧
      u (x a) = a ∧ g (x a) = y a ∧
      HasDerivAt g (dy / dx) (x a) ∧
      (∀ᶠ t in 𝓝 a, u (x t) = t ∧ g (x t) = y t) ∧
      (∀ᶠ z in 𝓝 (x a), x (u z) = z ∧ g z = y (u z)) := by
  have hF := hdx.hasFDerivAt_equiv hn
  have hStrict := hx.hasStrictDerivAt' hdx (by simp)
  let u := hStrict.localInverse x dx a hn
  have hu : u (x a) = a := (hStrict.eventually_left_inverse hn).self_of_nhds
  have hSu : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (x a) :=
    hx.to_localInverse hF (by simp)
  have hDu : HasDerivAt u dx⁻¹ (x a) :=
    (hStrict.to_localInverse hn).hasDerivAt
  have hY : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y (u (x a)) := by simpa only [hu] using hy
  have hDY : HasDerivAt y dy (u (x a)) := by simpa only [hu] using hdy
  refine ⟨y ∘ u, u, hY.comp _ hSu, hSu, hu, by simp [hu], ?_, ?_, ?_⟩
  · simpa [div_eq_mul_inv] using hDY.comp (x a) hDu
  · filter_upwards [hStrict.eventually_left_inverse hn] with t ht
    exact ⟨ht, congrArg y ht⟩
  · filter_upwards [hStrict.eventually_right_inverse hn] with z hz
    exact ⟨hz,rfl⟩

end LocalSmoothGraph

#print axioms LocalSmoothGraph.exists_graph
