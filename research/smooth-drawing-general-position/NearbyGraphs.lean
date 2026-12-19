import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

open Filter

namespace NearbyGraphs

/-- A zero of a shifted pair stays close to the crossing predicted by its slopes. -/
theorem crossing_error {a b x δ η ρ : ℝ} (ha : ρ ≤ |a - b|)
    {errorA errorB : ℝ}
    (hA : |errorA| ≤ η * |x|) (hB : |errorB| ≤ η * |x|)
    (hCross : a*x + errorA + δ*a^2 = b*x + errorB + δ*b^2) :
    ρ * |x + δ*(a+b)| ≤ 2*η* |x| := by
  have hFactor : (a-b)*(x+δ*(a+b)) = errorB-errorA := by
    linear_combination hCross
  calc
    ρ* |x+δ*(a+b)| ≤ |a-b| * |x+δ*(a+b)| :=
      mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    _ = |errorB-errorA| := by rw [← abs_mul, hFactor]
    _ ≤ |errorB|+|errorA| := abs_sub _ _
    _ ≤ _ := by linarith

theorem root_within {z x e : ℝ} (hError : |x+z| ≤ e* |x|) (he : e ≤ 1/2) :
    |x| ≤ 2* |z| := by
  have hTriangle : |x| ≤ |x+z| + |z| := by
    simpa using (abs_sub (x+z) z)
  have hxHalf : e* |x| ≤ (1/2) * |x| := mul_le_mul_of_nonneg_right he (abs_nonneg _)
  linarith

theorem separated_predicted_times {a b c x δ M η ρ : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hRate : 2*η ≤ ρ/2) (hSeparation : 16*η*M < ρ^2)
    (hAB : ρ ≤ |a-b|) (hAC : ρ ≤ |a-c|) (hBC : ρ ≤ |b-c|)
    (hSum : |a+b| ≤ 2*M)
    {ea eb ec : ℝ} (ha : |ea| ≤ η* |x|) (hb : |eb| ≤ η* |x|) (hc : |ec| ≤ η* |x|) :
    ¬ (a*x + ea + δ*a^2 = b*x + eb + δ*b^2 ∧
      a*x + ea + δ*a^2 = c*x + ec + δ*c^2) := by
  rintro ⟨hAbRoot,hAcRoot⟩
  have h1 := crossing_error hAB ha hb hAbRoot
  have h2 := crossing_error hAC ha hc hAcRoot
  have hRate' : 2*η/ρ ≤ 1/2 := by
    apply (div_le_iff₀ hρ).mpr
    linarith
  have hErr : |x+δ*(a+b)| ≤ (2*η/ρ)* |x| := by
    have hDiv : |x+δ*(a+b)| ≤ (2*η* |x|)/ρ :=
      (le_div_iff₀ hρ).2 (by simpa only [mul_comm ρ _] using h1)
    convert hDiv using 1
    ring
  have hX := root_within hErr hRate'
  have hXBound : |x| ≤ 4*δ*M := by
    rw [abs_mul, abs_of_pos hδ] at hX
    have hSum' := mul_le_mul_of_nonneg_left hSum hδ.le
    linarith
  have hTriangle : δ*ρ ≤ |x+δ*(a+b)| + |x+δ*(a+c)| := by
    have hSub : (x+δ*(a+b))-(x+δ*(a+c)) = δ*(b-c) := by ring
    have hT := abs_sub (x+δ*(a+b)) (x+δ*(a+c))
    rw [hSub, abs_mul, abs_of_pos hδ] at hT
    exact (mul_le_mul_of_nonneg_left hBC hδ.le).trans hT
  have hLower := mul_le_mul_of_nonneg_left hTriangle hρ.le
  have hBudget := mul_le_mul_of_nonneg_left hXBound (show 0 ≤ 4*η by positivity)
  have hStrict := mul_lt_mul_of_pos_right hSeparation hδ
  nlinarith [h1,h2,hLower,hBudget,hStrict]


theorem unique_interval_crossing {f g : ℝ → ℝ} {l r : ℝ} (hlr : l < r)
    (hf : ContinuousOn f (Set.Icc l r)) (hg : ContinuousOn g (Set.Icc l r))
    (hSlope : ∀ t ∈ Set.Ioo l r, 0 < deriv (f-g) t)
    (hLeft : f l < g l) (hRight : g r < f r) :
    ∃! x, x ∈ Set.Ioo l r ∧ f x = g x := by
  have hCont : ContinuousOn (f-g) (Set.Icc l r) := hf.sub hg
  have hMono : StrictMonoOn (f-g) (Set.Icc l r) :=
    strictMonoOn_of_deriv_pos (convex_Icc l r) hCont (by simpa only [interior_Icc] using hSlope)
  have hZero : (0 : ℝ) ∈ Set.Icc ((f-g) l) ((f-g) r) :=
    ⟨(sub_neg.mpr hLeft).le, (sub_pos.mpr hRight).le⟩
  obtain ⟨x,hx,hEq⟩ := intermediate_value_Icc hlr.le hCont hZero
  have hX : f x = g x := sub_eq_zero.mp hEq
  have hOpen : x ∈ Set.Ioo l r :=
    ⟨lt_of_le_of_ne hx.1 (by rintro rfl; exact hLeft.ne hX),
      lt_of_le_of_ne hx.2 (by rintro rfl; exact hRight.ne hX.symm)⟩
  refine ⟨x, ⟨hOpen,hX⟩, ?_⟩
  rintro y ⟨hy,hY⟩
  apply hMono.injOn ⟨hy.1.le,hy.2.le⟩ hx
  rw [hEq]
  exact sub_eq_zero.mpr hY

theorem cutoff_root_within {a b x δ B η ρ : ℝ} (hρ : 0 < ρ) (hη : 2*η ≤ ρ/2)
    (hab : ρ ≤ |a-b|) (hB : |B| ≤ 1) {ea eb : ℝ}
    (ha : |ea| ≤ η* |x|) (hb : |eb| ≤ η* |x|)
    (hCross : a*x + ea + δ*a^2*B = b*x + eb + δ*b^2*B) :
    |x| ≤ 2* |δ*(a+b)| := by
  have hCross' : a*x + ea + (δ*B)*a^2 = b*x + eb + (δ*B)*b^2 := by
    linear_combination hCross
  have hErr := crossing_error hab ha hb hCross'
  have hScaled : |x+(δ*B)*(a+b)| ≤ (2*η/ρ)* |x| := by
    have hDiv : |x+(δ*B)*(a+b)| ≤ (2*η* |x|)/ρ :=
      (le_div_iff₀ hρ).2 (by simpa only [mul_comm ρ _] using hErr)
    convert hDiv using 1
    ring
  have hSmall : 2*η/ρ ≤ 1/2 := (div_le_iff₀ hρ).2 (by linarith)
  have hX := root_within hScaled hSmall
  calc
    _ ≤ 2* |(δ*B)*(a+b)| := hX
    _ = 2*(|δ*(a+b)| * |B|) := by
      rw [abs_mul, abs_mul, abs_mul]
      ring
    _ ≤ _ := by
      have hProduct := mul_le_mul_of_nonneg_left hB (abs_nonneg (δ*(a+b)))
      linarith


def shifted (f bump : ℝ → ℝ) (δ a x : ℝ) : ℝ :=
  f x + δ*a^2*bump x

theorem shifted_derivative_positive {f g bump : ℝ → ℝ} {x a b δ ρ η K : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hB : DifferentiableAt ℝ bump x)
    (hab : ρ ≤ a-b)
    (hF : |deriv f x-a| ≤ η) (hG : |deriv g x-b| ≤ η)
    (hBump : |deriv bump x| ≤ K)
    (hShift : 2*η + |δ*(a^2-b^2)| * K < ρ) :
    0 < deriv (shifted f bump δ a - shifted g bump δ b) x := by
  have hDF : HasDerivAt (shifted f bump δ a) (deriv f x + (δ*a^2)*deriv bump x) x := by
    unfold shifted
    exact hf.hasDerivAt.add (hB.hasDerivAt.const_mul (δ*a^2))
  have hDG : HasDerivAt (shifted g bump δ b) (deriv g x + (δ*b^2)*deriv bump x) x := by
    unfold shifted
    exact hg.hasDerivAt.add (hB.hasDerivAt.const_mul (δ*b^2))
  rw [(hDF.sub hDG).deriv]
  have hErr := mul_le_mul_of_nonneg_left hBump (abs_nonneg (δ*(a^2-b^2)))
  have hEe : -(|δ*(a^2-b^2)| * K) ≤ δ*(a^2-b^2)*deriv bump x := by
    have hAbs := neg_abs_le (δ*(a^2-b^2)*deriv bump x)
    rw [abs_mul] at hAbs
    linarith
  nlinarith [(abs_le.mp hF).1, (abs_le.mp hG).2]

theorem shifted_end_sign {f g bump : ℝ → ℝ} {R a b δ η ρ : ℝ}
    (hR : 0 < R) (hA : ρ ≤ a-b) (hη : 2*η < ρ)
    (hLf : |f (-R)-a*(-R)| ≤ η*R) (hLg : |g (-R)-b*(-R)| ≤ η*R)
    (hRf : |f R-a*R| ≤ η*R) (hRg : |g R-b*R| ≤ η*R)
    (hCutL : bump (-R) = 0) (hCutR : bump R = 0) :
    shifted f bump δ a (-R) < shifted g bump δ b (-R) ∧
      shifted g bump δ b R < shifted f bump δ a R := by
  have hMargin := mul_pos (sub_pos.mpr hη) hR
  have hBound := mul_le_mul_of_nonneg_right hA hR.le
  simp [shifted, hCutL, hCutR]
  constructor <;> nlinarith [(abs_le.mp hLf).2, (abs_le.mp hLg).1,
    (abs_le.mp hRf).1, (abs_le.mp hRg).2]


theorem shifted_crosses_once {f g bump : ℝ → ℝ} {R a b δ η ρ K : ℝ}
    (hR : 0 < R) (hab : ρ ≤ a-b)
    (hf : ContinuousOn f (Set.Icc (-R) R)) (hg : ContinuousOn g (Set.Icc (-R) R))
    (hB : ContinuousOn bump (Set.Icc (-R) R))
    (hfDiff : ∀ x ∈ Set.Ioo (-R) R, DifferentiableAt ℝ f x)
    (hgDiff : ∀ x ∈ Set.Ioo (-R) R, DifferentiableAt ℝ g x)
    (hbDiff : ∀ x ∈ Set.Ioo (-R) R, DifferentiableAt ℝ bump x)
    (hfSlope : ∀ x ∈ Set.Ioo (-R) R, |deriv f x-a| ≤ η)
    (hgSlope : ∀ x ∈ Set.Ioo (-R) R, |deriv g x-b| ≤ η)
    (hBSlope : ∀ x ∈ Set.Ioo (-R) R, |deriv bump x| ≤ K)
    (hShift : 2*η + |δ*(a^2-b^2)| * K < ρ)
    (hLf : |f (-R)-a*(-R)| ≤ η*R) (hLg : |g (-R)-b*(-R)| ≤ η*R)
    (hRf : |f R-a*R| ≤ η*R) (hRg : |g R-b*R| ≤ η*R)
    (hCutL : bump (-R) = 0) (hCutR : bump R = 0) :
    ∃! x, x ∈ Set.Ioo (-R) R ∧ shifted f bump δ a x = shifted g bump δ b x := by
  have hLen : -R < R := by linarith
  have hK : 0 ≤ K := (abs_nonneg _).trans (hBSlope 0 ⟨by linarith,hR⟩)
  have hη : 2*η < ρ := by linarith [mul_nonneg (abs_nonneg (δ*(a^2-b^2))) hK]
  obtain ⟨hL,hR'⟩ := shifted_end_sign hR hab hη hLf hLg hRf hRg hCutL hCutR
  apply unique_interval_crossing hLen _ _ _ hL hR'
  · unfold shifted
    exact hf.add (continuousOn_const.mul hB)
  · unfold shifted
    exact hg.add (continuousOn_const.mul hB)
  · intro t ht
    exact shifted_derivative_positive (hfDiff t ht) (hgDiff t ht) (hbDiff t ht)
      hab (hfSlope t ht) (hgSlope t ht) (hBSlope t ht) hShift

theorem shifted_no_triple {f g h bump : ℝ → ℝ} {a b c δ η ρ M inner x : ℝ}
    (hρ : 0 < ρ) (hη : 0 ≤ η) (hδ : 0 < δ)
    (hRate : 2*η ≤ ρ/2) (hSeparation : 16*η*M < ρ^2)
    (hAB : ρ ≤ |a-b|) (hAC : ρ ≤ |a-c|) (hBC : ρ ≤ |b-c|)
    (hSum : |a+b| ≤ 2*M)
    (hSize : 2* |δ*(a+b)| ≤ inner) (hBump : ∀ t, |bump t| ≤ 1)
    (hFlat : ∀ t, |t| ≤ inner → bump t = 1)
    (hf : |f x-a*x| ≤ η* |x|) (hg : |g x-b*x| ≤ η* |x|) (hh : |h x-c*x| ≤ η* |x|) :
    ¬ (shifted f bump δ a x = shifted g bump δ b x ∧
      shifted f bump δ a x = shifted h bump δ c x) := by
  rintro ⟨hAB',hAC'⟩
  have hRoot : |x| ≤ 2* |δ*(a+b)| := by
    apply cutoff_root_within hρ hRate hAB (hBump x) hf hg
    unfold shifted at hAB'
    linear_combination hAB'
  have hBOne := hFlat x (hRoot.trans hSize)
  unfold shifted at hAB' hAC'
  rw [hBOne, mul_one, mul_one] at hAB' hAC'
  apply separated_predicted_times hρ hη hδ hRate hSeparation hAB hAC hBC hSum hf hg hh
  constructor
  · linear_combination hAB'
  · linear_combination hAC'


theorem graph_remainder {f : ℝ → ℝ} {a η R x : ℝ}
    (hR : 0 ≤ R) (hZero : f 0 = 0)
    (hDiff : ∀ t ∈ Set.Icc (-R) R, DifferentiableAt ℝ f t)
    (hSlope : ∀ t ∈ Set.Icc (-R) R, |deriv f t-a| ≤ η)
    (hx : x ∈ Set.Icc (-R) R) : |f x-a*x| ≤ η*|x| := by
  let e : ℝ → ℝ := fun t => f t-a*t
  have hDeriv (t : ℝ) (ht : t ∈ Set.Icc (-R) R) :
      HasDerivAt e (deriv f t-a) t := by
    have hLinear : HasDerivAt (fun s : ℝ => a*s) a t := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul a)
    exact (hDiff t ht).hasDerivAt.sub hLinear
  have hb : ∀ t ∈ Set.Icc (-R) R, ‖deriv e t‖ ≤ η := by
    intro t ht
    rw [(hDeriv t ht).deriv, Real.norm_eq_abs]
    exact hSlope t ht
  have hOrigin : (0 : ℝ) ∈ Set.Icc (-R) R := ⟨by linarith,hR⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hDeriv t ht).differentiableAt) hb (convex_Icc (-R) R) hOrigin hx
  simpa [e, hZero, Real.norm_eq_abs] using h


theorem common_slope_window {I : Type*} [Finite I] (f : I → ℝ → ℝ)
    (hCont : ∀ i, ContinuousAt (deriv (f i)) 0) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, ∀ t ∈ Set.Icc (-R) R,
      |deriv (f i) t - deriv (f i) 0| ≤ η := by
  have hEach (i : I) : ∀ᶠ x in nhds (0 : ℝ), |deriv (f i) x-deriv (f i) 0| < η := by
    have hDist := (Metric.continuousAt_iff.mp (hCont i)) η hη
    obtain ⟨r,hr,hT⟩ := hDist
    apply Filter.Eventually.mono (Metric.ball_mem_nhds 0 hr)
    intro t ht
    exact_mod_cast (by simpa only [Real.dist_eq] using hT (Metric.mem_ball.mp ht))
  have hAll : ∀ᶠ x in nhds (0 : ℝ), ∀ i, |deriv (f i) x-deriv (f i) 0| < η :=
    Filter.eventually_all.mpr hEach
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨r/2, by positivity, ?_⟩
  intro i t ht
  have htAbs : |t| ≤ r/2 := abs_le.mpr ht
  have htBall : t ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith
  exact (hBall htBall i).le

end NearbyGraphs

#print axioms NearbyGraphs.crossing_error
#print axioms NearbyGraphs.separated_predicted_times

#print axioms NearbyGraphs.unique_interval_crossing
#print axioms NearbyGraphs.cutoff_root_within

#print axioms NearbyGraphs.shifted_derivative_positive
#print axioms NearbyGraphs.shifted_end_sign

#print axioms NearbyGraphs.shifted_crosses_once
#print axioms NearbyGraphs.shifted_no_triple

#print axioms NearbyGraphs.graph_remainder

#print axioms NearbyGraphs.common_slope_window
