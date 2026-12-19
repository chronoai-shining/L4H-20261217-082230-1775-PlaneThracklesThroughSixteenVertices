import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace SmoothArcPatch

/-- Replace a smooth arc inside an interval by another smooth arc. If the two
parametrizations coincide near each endpoint, the patched parametrization is smooth. -/
private theorem piecewise_interval_eq_outside {F : Type*} {a b : ℝ} (f g : ℝ → F)
    (ha : (Ioo a b).piecewise g f =ᶠ[𝓝 a] f)
    (hb : (Ioo a b).piecewise g f =ᶠ[𝓝 b] f) (t : ℝ) (ht : t ∉ Ioo a b) :
    (Ioo a b).piecewise g f =ᶠ[𝓝 t] f := by
  rcases eq_or_ne t a with rfl | htA
  · exact ha
  rcases eq_or_ne t b with rfl | htB
  · exact hb
  have htOut : t < a ∨ b < t := by
    rcases not_and_or.mp ht with h | h
    · exact Or.inl (lt_of_le_of_ne (le_of_not_gt h) htA)
    · exact Or.inr (lt_of_le_of_ne (le_of_not_gt h) htB.symm)
  rcases htOut with htOut | htOut
  · filter_upwards [eventually_lt_nhds htOut] with x hx
    exact Set.piecewise_eq_of_notMem _ _ _ (fun h => hx.not_gt h.1)
  · filter_upwards [eventually_gt_nhds htOut] with x hx
    exact Set.piecewise_eq_of_notMem _ _ _ (fun h => hx.not_gt h.2)

theorem contDiff_piecewise_interval {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} (f g : ℝ → F)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (ha : (Ioo a b).piecewise g f =ᶠ[𝓝 a] f)
    (hb : (Ioo a b).piecewise g f =ᶠ[𝓝 b] f) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ((Ioo a b).piecewise g f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t ∈ Ioo a b
  · apply hg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.eventually_mem ht] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  · exact hf.contDiffAt.congr_of_eventuallyEq (piecewise_interval_eq_outside f g ha hb t ht)

/-- The horizontal chart coordinate is preserved by vertical replacement in
the chart. The formula expresses the replacement in the original coordinates. -/
theorem shear_replacement (x y p q s value : ℝ) :
    let z := x - p + s * (y-q)
    (p+z-s*value)-p+s*((q+value)-q) = z := by
  dsimp
  ring

/-- Patch one arc in shear coordinates. The horizontal coordinate is unchanged
at every parameter. The arc remains smooth and regular wherever its original
horizontal derivative is nonzero. -/
theorem exists_smooth_replacement_with_germs {x y f g : ℝ → ℝ} {a b p q s R : ℝ}
    (hR : 0 < R)
    (hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x)
    (hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hGraph : ∀ t ∈ Icc a b, f (x t - p + s * (y t-q)) = y t-q)
    (hKeep : ∀ z, R/2 ≤ |z| → g z = f z)
    (ha : |x a - p + s * (y a-q)| = R) (hb : |x b - p + s * (y b-q)| = R) :
    ∃ c : ℝ → ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c ∧
      (∀ t ∉ Ioo a b, c =ᶠ[𝓝 t] fun u => (x u,y u)) ∧
      (∀ t ∈ Ioo a b, (c t).2 = q + g (x t - p + s * (y t-q))) ∧
      (∀ t, (c t).1 - p + s * ((c t).2-q) = x t - p + s * (y t-q)) ∧
      (∀ t, deriv (fun u => x u - p + s * (y u-q)) t ≠ 0 → deriv c t ≠ 0) := by
  classical
  let X (t : ℝ) := x t - p + s * (y t-q)
  let fixed (t : ℝ) := (x t,y t)
  let replacement (t : ℝ) := (p + X t - s * g (X t), q + g (X t))
  let c := (Ioo a b).piecewise replacement fixed
  have hX : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X :=
    (hx.sub contDiff_const).add (contDiff_const.mul (hy.sub contDiff_const))
  have hGX : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t => g (X t)) := hg.comp hX
  have hReplacement : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) replacement :=
    ((contDiff_const.add hX).sub (contDiff_const.mul hGX)).prodMk (contDiff_const.add hGX)
  have hFixed : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fixed := hx.prodMk hy
  have hSame (t : ℝ) (ht : t ∈ Icc a b) (hLarge : R/2 ≤ |X t|) :
      replacement t = fixed t := by
    have hEq : g (X t) = y t-q := (hKeep _ hLarge).trans (hGraph t ht)
    simp only [replacement, fixed, hEq]
    apply Prod.ext <;> dsimp [X] <;> ring
  have hNear (e : ℝ) (he : |X e| = R) : ∀ᶠ t in 𝓝 e, R/2 ≤ |X t| := by
    have hCont := hX.continuous.abs.continuousAt (x := e)
    exact (hCont.tendsto.eventually (eventually_gt_nhds (by rw [he]; linarith))).mono
      fun _ h => h.le
  have hNearEq (e : ℝ) (he : |X e| = R) : c =ᶠ[𝓝 e] fixed := by
    filter_upwards [hNear e he] with u hu
    by_cases hIn : u ∈ Ioo a b
    · simpa [c,hIn] using hSame u ⟨hIn.1.le,hIn.2.le⟩ hu
    · simp [c,hIn]
  have hSmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c :=
    contDiff_piecewise_interval fixed replacement hFixed hReplacement (hNearEq a ha) (hNearEq b hb)
  have hHorizontal (t : ℝ) : (c t).1 - p + s * ((c t).2-q) = X t := by
    by_cases ht : t ∈ Ioo a b
    · simp only [c, Set.piecewise_eq_of_mem _ _ _ ht, replacement]
      exact shear_replacement (x t) (y t) p q s (g (X t))
    · simp [c, ht, fixed, X]
  refine ⟨c,hSmooth,?_,?_,hHorizontal,?_⟩
  · intro t ht
    exact piecewise_interval_eq_outside fixed replacement (hNearEq a ha) (hNearEq b hb) t ht
  · intro t ht
    rw [show c t = replacement t from Set.piecewise_eq_of_mem _ _ _ ht]
  · intro t ht hZero
    have hd := (hSmooth.differentiable (by simp) t).hasDerivAt
    have hv := hd.hasFDerivAt
    change deriv c t = 0 at hZero
    rw [hZero] at hv
    have hFirst : HasDerivAt (fun u => (c u).1) 0 t := by
      simpa using hv.fst.hasDerivAt
    have hSecond : HasDerivAt (fun u => (c u).2) 0 t := by
      simpa using hv.snd.hasDerivAt
    apply ht
    have hFirst' : HasDerivAt (fun u => (c u).1 - p) 0 t := hFirst.sub_const p
    have hSecond' : HasDerivAt (fun u => (c u).2 - q) 0 t := hSecond.sub_const q
    have hLinear : HasDerivAt (fun u => (c u).1-p+s*((c u).2-q)) 0 t := by
      simpa only [mul_zero,add_zero] using HasDerivAt.fun_add hFirst' (HasDerivAt.const_mul s hSecond')
    have hDeriv := hLinear.deriv
    have hFun : (fun u => (c u).1-p+s*((c u).2-q)) = X := funext hHorizontal
    simpa [hFun] using hDeriv

theorem exists_smooth_replacement {x y f g : ℝ → ℝ} {a b p q s R : ℝ}
    (hR : 0 < R)
    (hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x)
    (hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hGraph : ∀ t ∈ Icc a b, f (x t - p + s * (y t-q)) = y t-q)
    (hKeep : ∀ z, R/2 ≤ |z| → g z = f z)
    (ha : |x a - p + s * (y a-q)| = R) (hb : |x b - p + s * (y b-q)| = R) :
    ∃ c : ℝ → ℝ × ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) c ∧
      (∀ t ∉ Ioo a b, c t = (x t,y t)) ∧
      (∀ t ∈ Ioo a b, (c t).2 = q + g (x t - p + s * (y t-q))) ∧
      (∀ t, (c t).1 - p + s * ((c t).2-q) = x t - p + s * (y t-q)) ∧
      (∀ t, deriv (fun u => x u - p + s * (y u-q)) t ≠ 0 → deriv c t ≠ 0) := by
  obtain ⟨c,hC,hOutside,hRest⟩ :=
    exists_smooth_replacement_with_germs hR hx hy hg hGraph hKeep ha hb
  exact ⟨c,hC,fun t ht => (hOutside t ht).self_of_nhds,hRest⟩

end SmoothArcPatch

#print axioms SmoothArcPatch.contDiff_piecewise_interval
#print axioms SmoothArcPatch.shear_replacement
#print axioms SmoothArcPatch.exists_smooth_replacement
#print axioms SmoothArcPatch.exists_smooth_replacement_with_germs
