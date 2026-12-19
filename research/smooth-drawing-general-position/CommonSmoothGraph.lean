import GraphChartDirection
import LocalSmoothGraph

open Filter
open scoped Topology

namespace CommonSmoothGraph

/-- A common shear gives graphs of all concurrent arcs, with distinct slopes. -/
theorem exists_chart {I : Type*} [Fintype I] (x y : I → ℝ → ℝ)
    (a dx dy : I → ℝ) {p q : ℝ}
    (hx : ∀ i, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (x i) (a i))
    (hy : ∀ i, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (y i) (a i))
    (hdx : ∀ i, HasDerivAt (x i) (dx i) (a i))
    (hdy : ∀ i, HasDerivAt (y i) (dy i) (a i))
    (hp : ∀ i, x i (a i) = p) (hq : ∀ i, y i (a i) = q)
    (hn : ∀ i, (dx i, dy i) ≠ (0 : ℝ × ℝ))
    (ht : ∀ i j, i ≠ j → dx i * dy j - dy i * dx j ≠ 0) :
    ∃ (s : ℝ) (g u : I → ℝ → ℝ),
      (∀ i, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i) 0 ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) 0 ∧
        g i 0 = 0 ∧ u i 0 = a i) ∧
      Function.Injective (fun i => deriv (g i) 0) ∧
      (∀ i, ∀ᶠ t in 𝓝 (a i),
        let z := x i t - p + s * (y i t - q)
        u i z = t ∧ g i z = y i t - q) ∧
      (∀ i, ∀ᶠ z in 𝓝 (0 : ℝ),
        x i (u i z) - p + s * (y i (u i z) - q) = z ∧
        g i z = y i (u i z) - q) := by
  obtain ⟨s, hs⟩ := GraphChartDirection.finite_no_vertical (fun i => (dx i, dy i)) hn
  let X (i : I) (t : ℝ) := x i t - p + s * (y i t - q)
  let Y (i : I) (t : ℝ) := y i t - q
  have hX (i : I) : X i (a i) = 0 := by simp [X, hp, hq]
  have hY (i : I) : Y i (a i) = 0 := by simp [Y, hq]
  have hxS (i : I) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X i) (a i) :=
    ((hx i).sub contDiffAt_const).add (contDiffAt_const.mul ((hy i).sub contDiffAt_const))
  have hyS (i : I) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y i) (a i) :=
    (hy i).sub contDiffAt_const
  have hxD (i : I) : HasDerivAt (X i) (dx i + s * dy i) (a i) :=
    ((hdx i).sub_const p).add (((hdy i).sub_const q).const_mul s)
  have hyD (i : I) : HasDerivAt (Y i) (dy i) (a i) := (hdy i).sub_const q
  have hChart (i : I) :
      ∃ g u : ℝ → ℝ,
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g 0 ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u 0 ∧
        g 0 = 0 ∧ u 0 = a i ∧
        HasDerivAt g (dy i / (dx i + s * dy i)) 0 ∧
        (∀ᶠ t in 𝓝 (a i), u (X i t) = t ∧ g (X i t) = Y i t) ∧
        (∀ᶠ z in 𝓝 (0 : ℝ), X i (u z) = z ∧ g z = Y i (u z)) := by
    obtain ⟨g, u, hg, hu, hu₀, hg₀, hd, hL, hR⟩ :=
      LocalSmoothGraph.exists_graph (hxS i) (hyS i) (hxD i) (hyD i) (hs i)
    rw [hX i] at hg hu hu₀ hg₀ hd hR
    exact ⟨g, u, hg, hu, hg₀.trans (hY i), hu₀, hd, hL, hR⟩
  choose g u hg hu hg₀ hu₀ hd hL hR using hChart
  refine ⟨s, g, u, fun i => ⟨hg i, hu i, hg₀ i, hu₀ i⟩, ?_, hL, hR⟩
  intro i j he
  by_contra hij
  have hSlopes := GraphChartDirection.distinct_slopes (t := s) (hs i) (hs j) (ht i j hij)
  apply hSlopes
  exact (hd i).deriv.symm.trans (he.trans (hd j).deriv)

end CommonSmoothGraph

#print axioms CommonSmoothGraph.exists_chart
