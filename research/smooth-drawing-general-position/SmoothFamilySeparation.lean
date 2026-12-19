import NearbyGraphs
import PerturbationSize
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.Order.Compact

open Set

namespace SmoothFamilySeparation

theorem separate_finite_graphs_in_box {I : Type*} [Fintype I] (f : I → ℝ → ℝ)
    (hSmooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i))
    (hOrigin : ∀ i, f i 0 = 0) (hSlopes : Function.Injective (fun i => deriv (f i) 0))
    {bound height : ℝ} (hBound : 0 < bound) (hHeight : 0 < height) :
    ∃ (R : ℝ) (g : I → ℝ → ℝ), 0 < R ∧ R < bound ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i)) ∧
      (∀ i x, R / 2 ≤ |x| → g i x = f i x) ∧
      (∀ i x, x ∈ Icc (-R) R → |g i x| < height) ∧
      (∀ i j, i ≠ j → ∃! x, x ∈ Ioo (-R) R ∧ g i x = g j x) ∧
      (∀ i j, i ≠ j → ∀ x ∈ Ioo (-R) R, deriv (g i) x ≠ deriv (g j) x) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ Icc (-R) R,
        ¬ (g i x = g j x ∧ g i x = g k x) := by
  let a : I → ℝ := fun i => deriv (f i) 0
  obtain ⟨M,ρ,hM,hρ,hBounds,hSeparation⟩ := PerturbationSize.finite_slope_bounds a hSlopes
  let η := min (ρ/8) (ρ^2/(32*M))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hEta₁ : η ≤ ρ/8 := min_le_left _ _
  have hEta₂ : η * (32*M) ≤ ρ^2 :=
    (le_div_iff₀ (by positivity : 0 < 32*M)).mp (min_le_right _ _)
  have hSep : 16*η*M < ρ^2 := by nlinarith
  have hContDeriv (i : I) : Continuous (deriv (f i)) :=
    (hSmooth i).continuous_deriv (by norm_num)
  have hDiff (i : I) (x : ℝ) : DifferentiableAt ℝ (f i) x :=
    (hSmooth i).differentiable (by simp) x
  obtain ⟨window,hW,hWindow'⟩ := NearbyGraphs.common_slope_window f
    (fun i => (hContDeriv i).continuousAt) hη
  let Kbox := 2*M + η
  have hKbox : 0 < Kbox := by dsimp [Kbox]; positivity
  let R := min (min window (bound / 2)) (height / (2*Kbox))
  have hR : 0 < R := lt_min (lt_min hW (by positivity)) (by positivity)
  have hRadiusBound : R < bound := (min_le_left _ _).trans_lt
    ((min_le_right _ _).trans_lt (by linarith))
  have hRadiusWindow : R ≤ window := (min_le_left _ _).trans (min_le_left _ _)
  have hRBox : R * (2*Kbox) ≤ height :=
    (le_div_iff₀ (by positivity : 0 < 2*Kbox)).mp (min_le_right _ _)
  have hWindow (i : I) (t : ℝ) (ht : t ∈ Icc (-R) R) :
      |deriv (f i) t - a i| ≤ η := by
    apply hWindow' i t
    exact ⟨(neg_le_neg hRadiusWindow).trans ht.1, ht.2.trans hRadiusWindow⟩
  have hErr (i : I) (x : ℝ) (hx : x ∈ Icc (-R) R) : |f i x-a i*x| ≤ η*|x| :=
    NearbyGraphs.graph_remainder hR.le (hOrigin i) (fun t _ => hDiff i t) (hWindow i) hx
  let bump : ContDiffBump (0 : ℝ) := ⟨R/4,R/2,by positivity,by linarith⟩
  have hBCont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump : ℝ → ℝ) := bump.contDiff
  have hBDeriv : Continuous (deriv (bump : ℝ → ℝ)) := hBCont.continuous_deriv (by norm_num)
  obtain ⟨K₀,hK₀⟩ := isCompact_Icc.bddAbove_image
    (hBDeriv.abs.continuousOn : ContinuousOn (fun x => |deriv (bump : ℝ → ℝ) x|) (Icc (-R) R))
  let K := max 1 K₀
  have hK : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hBSlope (t : ℝ) (ht : t ∈ Icc (-R) R) :
      |deriv (bump : ℝ → ℝ) t| ≤ K := (hK₀ ⟨t,ht,rfl⟩).trans (le_max_right _ _)
  obtain ⟨δ,hδ,hShift⟩ := PerturbationSize.exists_shift (inner := R/4) (by positivity) hM hK hρ
  let g (i : I) := NearbyGraphs.shifted (f i) bump δ (a i)
  have hOutside (x : ℝ) (hx : R/2 ≤ |x|) : bump x = 0 :=
    bump.zero_of_le_dist (by simpa [Real.dist_eq] using hx)
  have hBump₀ (x : ℝ) : |bump x| ≤ 1 := by
    rw [abs_of_nonneg bump.nonneg]
    exact bump.le_one
  have hFlat (x : ℝ) (hx : |x| ≤ R/4) : bump x = 1 :=
    bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall,Real.dist_eq] using hx)
  have hL : bump (-R) = 0 := hOutside _ (by rw [abs_neg,abs_of_pos hR]; linarith)
  have hR' : bump R = 0 := hOutside _ (by rw [abs_of_pos hR]; linarith)
  have hPair (i j : I) (hGt : ρ ≤ a i - a j) :
      ∃! x, x ∈ Ioo (-R) R ∧ g i x = g j x := by
    have hT := (hShift (a i) (a j) (hBounds i) (hBounds j)).2
    have hP := NearbyGraphs.shifted_crosses_once hR hGt
      (hSmooth i).continuous.continuousOn (hSmooth j).continuous.continuousOn
      hBCont.continuous.continuousOn (fun x _ => hDiff i x) (fun x _ => hDiff j x)
      (fun x _ => hBCont.differentiable (by simp) x)
      (fun x hx => hWindow i x ⟨hx.1.le,hx.2.le⟩)
      (fun x hx => hWindow j x ⟨hx.1.le,hx.2.le⟩)
      (fun x hx => hBSlope x ⟨hx.1.le,hx.2.le⟩)
      (by linarith : 2*η + |δ*(a i^2-a j^2)| * K < ρ)
      (by simpa [abs_of_pos hR] using hErr i (-R) ⟨le_rfl,by linarith⟩)
      (by simpa [abs_of_pos hR] using hErr j (-R) ⟨le_rfl,by linarith⟩)
      (by simpa [abs_of_pos hR] using hErr i R ⟨by linarith,le_rfl⟩)
      (by simpa [abs_of_pos hR] using hErr j R ⟨by linarith,le_rfl⟩) hL hR'
    exact hP
  have hSmoothG (i : I) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i) :=
    (hSmooth i).add (contDiff_const.mul hBCont)
  have hDiffG (i : I) (x : ℝ) : DifferentiableAt ℝ (g i) x :=
    (hSmoothG i).differentiable (by simp) x
  have hOrient (i j : I) (hGt : ρ ≤ a i - a j) (x : ℝ) (hx : x ∈ Ioo (-R) R) :
      deriv (g j) x < deriv (g i) x := by
    have hT := (hShift (a i) (a j) (hBounds i) (hBounds j)).2
    have hxC : x ∈ Icc (-R) R := ⟨hx.1.le,hx.2.le⟩
    have hPos : 0 < deriv (g i - g j) x :=
      NearbyGraphs.shifted_derivative_positive (hDiff i x) (hDiff j x)
        (hBCont.differentiable (by simp) x) hGt
        (hWindow i x hxC) (hWindow j x hxC) (hBSlope x hxC)
        (by linarith)
    rw [deriv_sub (hDiffG i x) (hDiffG j x)] at hPos
    exact sub_pos.mp hPos
  have hHeightG (i : I) (x : ℝ) (hx : x ∈ Icc (-R) R) : |g i x| < height := by
    have hAbsX : |x| ≤ R := abs_le.mpr hx
    have hBase : |f i x| ≤ (M+η)*R := by
      calc
        |f i x| = |(f i x-a i*x) + a i*x| := by congr 1; ring
        _ ≤ |f i x-a i*x| + |a i*x| := abs_add_le _ _
        _ ≤ (M+η)*R := by
          rw [abs_mul]
          have hA := mul_le_mul (hBounds i) hAbsX (abs_nonneg x) hM.le
          have hE := (hErr i x hx).trans (mul_le_mul_of_nonneg_left hAbsX hη.le)
          linarith
    have hSmall := (hShift (a i) (a i) (hBounds i) (hBounds i)).1
    have hSmall' : δ*|a i| ≤ R := by
      rw [show a i+a i = 2*a i by ring, abs_mul, abs_of_nonneg hδ.le,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hSmall
      nlinarith
    have hQuadratic : |δ*(a i)^2| ≤ R*M := by
      rw [abs_mul,abs_of_nonneg hδ.le,abs_pow,pow_two,← mul_assoc]
      exact mul_le_mul hSmall' (hBounds i) (abs_nonneg _) hR.le
    have hShifted : |δ*(a i)^2 * bump x| ≤ R*M := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hBump₀ x) (abs_nonneg _)).trans
        (by simpa using hQuadratic)
    calc
      |g i x| ≤ |f i x| + |δ*(a i)^2 * bump x| := abs_add_le _ _
      _ ≤ R*Kbox := by dsimp [Kbox]; linarith
      _ < height := by nlinarith
  refine ⟨R,g,hR,hRadiusBound,hSmoothG,?_,hHeightG,?_,?_,?_⟩
  · intro i x hx
    simp [g, NearbyGraphs.shifted, hOutside x hx]
  · intro i j hij
    rcases le_total (a j) (a i) with h | h
    · exact hPair i j (by simpa [abs_of_nonneg (sub_nonneg.mpr h)] using hSeparation i j hij)
    · have hOriented := hPair j i
        (by simpa [abs_of_nonneg (sub_nonneg.mpr h)] using hSeparation j i hij.symm)
      obtain ⟨x, hx, unique⟩ := hOriented
      refine ⟨x, ⟨hx.1, hx.2.symm⟩, ?_⟩
      intro y hy
      exact unique y ⟨hy.1,hy.2.symm⟩
  · intro i j hij x hx
    rcases le_total (a j) (a i) with h | h
    · exact (hOrient i j (by simpa [abs_of_nonneg (sub_nonneg.mpr h)] using hSeparation i j hij)
        x hx).ne'
    · exact (hOrient j i (by simpa [abs_of_nonneg (sub_nonneg.mpr h)] using hSeparation j i hij.symm)
        x hx).ne
  · intro i j k hij hik hjk x hx
    have hSum : |a i+a j| ≤ 2*M := (abs_add_le _ _).trans (by linarith [hBounds i,hBounds j])
    have hSize := (hShift (a i) (a j) (hBounds i) (hBounds j)).1
    exact NearbyGraphs.shifted_no_triple hρ hη.le hδ (by linarith) hSep
      (hSeparation i j hij) (hSeparation i k hik) (hSeparation j k hjk) hSum
      (by linarith : 2*|δ*(a i+a j)| ≤ R/4) hBump₀ hFlat
      (hErr i x hx) (hErr j x hx) (hErr k x hx)

theorem separate_finite_graphs_below {I : Type*} [Fintype I] (f : I → ℝ → ℝ)
    (hSmooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i))
    (hOrigin : ∀ i, f i 0 = 0) (hSlopes : Function.Injective (fun i => deriv (f i) 0))
    {bound : ℝ} (hBound : 0 < bound) :
    ∃ (R : ℝ) (g : I → ℝ → ℝ), 0 < R ∧ R < bound ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i)) ∧
      (∀ i x, R / 2 ≤ |x| → g i x = f i x) ∧
      (∀ i j, i ≠ j → ∃! x, x ∈ Ioo (-R) R ∧ g i x = g j x) ∧
      (∀ i j, i ≠ j → ∀ x ∈ Ioo (-R) R, deriv (g i) x ≠ deriv (g j) x) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ Icc (-R) R,
        ¬ (g i x = g j x ∧ g i x = g k x) := by
  obtain ⟨R,g,hR,hSmall,hG,hSupport,_,hRest⟩ :=
    separate_finite_graphs_in_box f hSmooth hOrigin hSlopes hBound zero_lt_one
  exact ⟨R,g,hR,hSmall,hG,hSupport,hRest⟩

theorem separate_finite_graphs {I : Type*} [Fintype I] (f : I → ℝ → ℝ)
    (hSmooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f i))
    (hOrigin : ∀ i, f i 0 = 0) (hSlopes : Function.Injective (fun i => deriv (f i) 0)) :
    ∃ (R : ℝ) (g : I → ℝ → ℝ), 0 < R ∧
      (∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g i)) ∧
      (∀ i x, R / 2 ≤ |x| → g i x = f i x) ∧
      (∀ i j, i ≠ j → ∃! x, x ∈ Ioo (-R) R ∧ g i x = g j x) ∧
      (∀ i j, i ≠ j → ∀ x ∈ Ioo (-R) R, deriv (g i) x ≠ deriv (g j) x) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ x ∈ Icc (-R) R,
        ¬ (g i x = g j x ∧ g i x = g k x) := by
  obtain ⟨R,g,hR,_,hRest⟩ := separate_finite_graphs_below f hSmooth hOrigin hSlopes zero_lt_one
  exact ⟨R,g,hR,hRest⟩

end SmoothFamilySeparation

#print axioms SmoothFamilySeparation.separate_finite_graphs
#print axioms SmoothFamilySeparation.separate_finite_graphs_below
#print axioms SmoothFamilySeparation.separate_finite_graphs_in_box
