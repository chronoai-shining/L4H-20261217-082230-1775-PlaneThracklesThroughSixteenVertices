import GraphChartDirection
import SmoothGraphExtension
import SmoothFamilySeparation

open Filter
open scoped Topology

namespace SmoothChartPerturbation

/-- A common shear gives graphs of all concurrent arcs, with distinct slopes. -/
theorem exists_global_chart {I : Type*} [Fintype I] (x y : I → ℝ → ℝ)
    (a dx dy : I → ℝ) {p q : ℝ}
    (hx : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (x i))
    (hy : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (y i))
    (hdx : ∀ i, HasDerivAt (x i) (dx i) (a i))
    (hdy : ∀ i, HasDerivAt (y i) (dy i) (a i))
    (hp : ∀ i, x i (a i) = p) (hq : ∀ i, y i (a i) = q)
    (hn : ∀ i, (dx i, dy i) ≠ (0 : ℝ × ℝ))
    (ht : ∀ i j, i ≠ j → dx i * dy j - dy i * dx j ≠ 0) :
    ∃ (s : ℝ) (g u : I → ℝ → ℝ),
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i) ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u i) 0 ∧
        g i 0 = 0 ∧ u i 0 = a i) ∧
      (∀ i, deriv (fun t => x i t - p + s * (y i t - q)) (a i) ≠ 0) ∧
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
  have hxS (i : I) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X i) :=
    ((hx i).sub contDiff_const).add (contDiff_const.mul ((hy i).sub contDiff_const))
  have hyS (i : I) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Y i) :=
    (hy i).sub contDiff_const
  have hxD (i : I) : HasDerivAt (X i) (dx i + s * dy i) (a i) :=
    ((hdx i).sub_const p).add (((hdy i).sub_const q).const_mul s)
  have hyD (i : I) : HasDerivAt (Y i) (dy i) (a i) := (hdy i).sub_const q
  have hChart (i : I) :
      ∃ g u : ℝ → ℝ,
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g ∧
        ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u 0 ∧
        g 0 = 0 ∧ u 0 = a i ∧
        HasDerivAt g (dy i / (dx i + s * dy i)) 0 ∧
        (∀ᶠ t in 𝓝 (a i), u (X i t) = t ∧ g (X i t) = Y i t) ∧
        (∀ᶠ z in 𝓝 (0 : ℝ), X i (u z) = z ∧ g z = Y i (u z)) := by
    obtain ⟨g, u, hg, hu, hu₀, hg₀, hd, hL, hR⟩ :=
      SmoothGraphExtension.exists_global_graph (hxS i) (hyS i) (hxD i) (hyD i) (hs i)
    rw [hX i] at hu hu₀ hg₀ hd hR
    exact ⟨g, u, hg, hu, hg₀.trans (hY i), hu₀, hd, hL, hR⟩
  choose g u hg hu hg₀ hu₀ hd hL hR using hChart
  have hReg (i : I) : deriv (X i) (a i) ≠ 0 := by
    rw [(hxD i).deriv]
    exact hs i
  refine ⟨s, g, u, fun i => ⟨hg i, hu i, hg₀ i, hu₀ i⟩, hReg, ?_, hL, hR⟩
  intro i j he
  by_contra hij
  have hSlopes := GraphChartDirection.distinct_slopes (t := s) (hs i) (hs j) (ht i j hij)
  apply hSlopes
  exact (hd i).deriv.symm.trans (he.trans (hd j).deriv)

open Set

/-- Put the concurrent curves in a single shear chart and perturb the graphs
there. The returned unperturbed graphs agree with the original arcs locally.
The perturbed graphs agree with them outside half of the crossing interval. -/
theorem exists_separated_chart_near {I : Type*} [Fintype I] (x y : I → ℝ → ℝ)
    (a dx dy : I → ℝ) {p q : ℝ}
    (hx : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (x i))
    (hy : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (y i))
    (hdx : ∀ i, HasDerivAt (x i) (dx i) (a i))
    (hdy : ∀ i, HasDerivAt (y i) (dy i) (a i))
    (hp : ∀ i, x i (a i) = p) (hq : ∀ i, y i (a i) = q)
    (hn : ∀ i, (dx i, dy i) ≠ (0 : ℝ × ℝ))
    (ht : ∀ i j, i ≠ j → dx i * dy j - dy i * dx j ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s R : ℝ) (f g u : I → ℝ → ℝ), 0 < R ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i) ∧ u i 0 = a i) ∧
      (∀ i, ∀ᶠ t in 𝓝 (a i),
        let z := x i t - p + s * (y i t - q)
        u i z = t ∧ f i z = y i t - q) ∧
      (∀ i z, z ∈ Icc (-R) R →
        x i (u i z) - p + s * (y i (u i z) - q) = z ∧
        f i z = y i (u i z) - q) ∧
      (∀ i z, R / 2 ≤ |z| → g i z = f i z) ∧
      (∀ i z, z ∈ Icc (-R) R →
        (p + z - s * g i z, q + g i z) ∈ Metric.ball (p,q) ε) ∧
      (∀ i j, i ≠ j → ∃! z, z ∈ Ioo (-R) R ∧ g i z = g j z) ∧
      (∀ i j, i ≠ j → ∀ z ∈ Ioo (-R) R, deriv (g i) z ≠ deriv (g j) z) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ z ∈ Icc (-R) R,
        ¬ (g i z = g j z ∧ g i z = g k z) := by
  obtain ⟨s,f,u,hF,_,hSlopes,hLeft,hRight⟩ := exists_global_chart x y a dx dy hx hy hdx hdy hp hq hn ht
  obtain ⟨limit,hLimit,hCommon⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_all.mpr hRight)
  let cap := min limit (ε/2)
  let height := ε / (2*(1+|s|))
  have hcap : 0 < cap := lt_min hLimit (by positivity)
  have hheight : 0 < height := by dsimp [height]; positivity
  obtain ⟨R,g,hR,hSmall,hG,hOutside,hVertical,hCross,hTan,hTriple⟩ :=
    SmoothFamilySeparation.separate_finite_graphs_in_box f (fun i => (hF i).1)
      (fun i => (hF i).2.2.1) hSlopes hcap hheight
  refine ⟨s,R,f,g,u,hR,fun i => ⟨(hF i).1, hG i, (hF i).2.2.2⟩,
    hLeft,?_,hOutside,?_,hCross,hTan,hTriple⟩
  · intro i z hz
    apply hCommon z _ i
    simpa [Metric.mem_ball, Real.dist_eq] using
      ((abs_le.mpr hz).trans_lt (hSmall.trans_le (min_le_left limit (ε/2))))
  · intro i z hz
    have hZ : |z| < ε/2 := (abs_le.mpr hz).trans_lt
      (hSmall.trans_le (min_le_right limit (ε/2)))
    have hV := hVertical i z hz
    have hV' : |g i z| * (2*(1+|s|)) < ε :=
      (lt_div_iff₀ (by positivity : 0 < 2*(1+|s|))).mp hV
    have hVMul : 0 ≤ |g i z| * |s| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq]
    have hFirst : p + z - s * g i z - p = z - s * g i z := by ring
    have hSecond : q + g i z - q = g i z := by ring
    rw [hFirst,hSecond]
    refine ⟨(abs_sub _ _).trans_lt ?_,?_⟩
    · rw [abs_mul]
      nlinarith [abs_nonneg (g i z)]
    · nlinarith [abs_nonneg (g i z)]

theorem exists_separated_chart {I : Type*} [Fintype I] (x y : I → ℝ → ℝ)
    (a dx dy : I → ℝ) {p q : ℝ}
    (hx : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (x i))
    (hy : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (y i))
    (hdx : ∀ i, HasDerivAt (x i) (dx i) (a i))
    (hdy : ∀ i, HasDerivAt (y i) (dy i) (a i))
    (hp : ∀ i, x i (a i) = p) (hq : ∀ i, y i (a i) = q)
    (hn : ∀ i, (dx i, dy i) ≠ (0 : ℝ × ℝ))
    (ht : ∀ i j, i ≠ j → dx i * dy j - dy i * dx j ≠ 0) :
    ∃ (s R : ℝ) (f g u : I → ℝ → ℝ), 0 < R ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i) ∧
        ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i) ∧ u i 0 = a i) ∧
      (∀ i, ∀ᶠ t in 𝓝 (a i),
        let z := x i t - p + s * (y i t - q)
        u i z = t ∧ f i z = y i t - q) ∧
      (∀ i z, z ∈ Icc (-R) R →
        x i (u i z) - p + s * (y i (u i z) - q) = z ∧
        f i z = y i (u i z) - q) ∧
      (∀ i z, R / 2 ≤ |z| → g i z = f i z) ∧
      (∀ i j, i ≠ j → ∃! z, z ∈ Ioo (-R) R ∧ g i z = g j z) ∧
      (∀ i j, i ≠ j → ∀ z ∈ Ioo (-R) R, deriv (g i) z ≠ deriv (g j) z) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ z ∈ Icc (-R) R,
        ¬ (g i z = g j z ∧ g i z = g k z) := by
  obtain ⟨s,R,f,g,u,hR,hG,hLeft,hRight,hOutside,_,hRest⟩ :=
    exists_separated_chart_near x y a dx dy hx hy hdx hdy hp hq hn ht zero_lt_one
  exact ⟨s,R,f,g,u,hR,hG,hLeft,hRight,hOutside,hRest⟩


end SmoothChartPerturbation

#print axioms SmoothChartPerturbation.exists_separated_chart
#print axioms SmoothChartPerturbation.exists_separated_chart_near
