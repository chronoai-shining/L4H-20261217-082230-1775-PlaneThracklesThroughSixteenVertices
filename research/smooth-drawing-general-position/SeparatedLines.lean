import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace SeparatedLines

def line (δ slope x : ℝ) : ℝ := slope * x + δ * slope^2

theorem unique_crossing {δ a b x y : ℝ} (hab : a ≠ b) :
    line δ a x = y ∧ line δ b x = y ↔ x = -δ*(a+b) ∧ y = -δ*a*b := by
  constructor
  · rintro ⟨ha,hb⟩
    have hfactor : (a-b)*(x+δ*(a+b)) = 0 := by
      unfold line at ha hb
      linear_combination ha - hb
    have hx : x = -δ*(a+b) := by
      have := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hab)
      linarith
    refine ⟨hx, ?_⟩
    rw [← ha, hx]
    unfold line
    ring
  · rintro ⟨rfl,rfl⟩
    constructor <;> unfold line <;> ring

theorem no_triple {δ a b c x y : ℝ} (hδ : δ ≠ 0) (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ (line δ a x = y ∧ line δ b x = y ∧ line δ c x = y) := by
  intro ⟨ha,hb,hc⟩
  have hXab := (unique_crossing hab).1 ⟨ha,hb⟩ |>.1
  have hXac := (unique_crossing hac).1 ⟨ha,hc⟩ |>.1
  have hMul : δ * (b-c) = 0 := by linear_combination hXab - hXac
  exact hbc (sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hδ))

theorem crossing_within {δ a b M x y : ℝ} (hab : a ≠ b)
    (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M)
    (h : line δ a x = y ∧ line δ b x = y) :
    |x| ≤ 2* |δ| * M ∧ |y| ≤ |δ| * M^2 := by
  rcases (unique_crossing hab).1 h with ⟨rfl,rfl⟩
  constructor
  · rw [abs_mul, abs_neg]
    have hAB : |a+b| ≤ 2*M := (abs_add_le _ _).trans (by linarith)
    calc
      |δ| * |a+b| ≤ |δ| * (2*M) := mul_le_mul_of_nonneg_left hAB (abs_nonneg _)
      _ = 2* |δ| * M := by ring
  · simp only [abs_mul, abs_neg]
    calc
      |δ| * |a| * |b| ≤ |δ| * M*M :=
        mul_le_mul (mul_le_mul_of_nonneg_left ha (abs_nonneg _)) hb
          (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM)
      _ = |δ| * M^2 := by ring


def cutoffLine (bump : ℝ → ℝ) (δ slope x : ℝ) : ℝ :=
  slope*x + δ*slope^2*bump x

theorem cutoff_crossing {bump : ℝ → ℝ} {a b δ r x y : ℝ}
    (hab : a ≠ b) (hBump : ∀ t, |bump t| ≤ 1)
    (hFlat : ∀ t, |t| ≤ r → bump t = 1)
    (hSmall : |δ * (a+b)| ≤ r) :
    cutoffLine bump δ a x = y ∧ cutoffLine bump δ b x = y ↔
      x = -δ*(a+b) ∧ y = -δ*a*b := by
  constructor
  · intro ⟨ha,hb⟩
    have hFactor : (a-b)*(x + δ*(a+b)*bump x) = 0 := by
      unfold cutoffLine at ha hb
      linear_combination ha - hb
    have hZero := (mul_eq_zero.mp hFactor).resolve_left (sub_ne_zero.mpr hab)
    have hX : x = -(δ*(a+b)*bump x) := by linarith
    have hCore : |x| ≤ r := calc
      |x| = |δ*(a+b)| * |bump x| := by
        nth_rw 1 [hX]
        rw [abs_neg, abs_mul]
      _ ≤ |δ*(a+b)| * 1 := mul_le_mul_of_nonneg_left (hBump x) (abs_nonneg _)
      _ ≤ r := by simpa using hSmall
    have hFlatX := hFlat x hCore
    apply (unique_crossing hab).mp
    exact ⟨by simpa [cutoffLine, line, hFlatX] using ha,
      by simpa [cutoffLine, line, hFlatX] using hb⟩
  · rintro ⟨rfl,rfl⟩
    have hFlatX : bump (-δ*(a+b)) = 1 := hFlat _ (by simpa [abs_mul] using hSmall)
    simp only [cutoffLine, hFlatX, mul_one]
    constructor <;> ring

theorem cutoff_agrees {bump : ℝ → ℝ} {δ slope x : ℝ} (hx : bump x = 0) :
    cutoffLine bump δ slope x = slope*x := by simp [cutoffLine, hx]


theorem smooth_local_separation {inner outer δ : ℝ}
    (hInner : 0 < inner) (hWidth : inner < outer) :
    ∃ f : ℝ → ℝ → ℝ,
      (∀ a, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f a)) ∧
      (∀ a x, outer ≤ |x| → f a x = a*x) ∧
      (∀ a b x y, a ≠ b → |δ*(a+b)| < inner →
        (f a x = y ∧ f b x = y ↔ x = -δ*(a+b) ∧ y = -δ*a*b)) ∧
      (∀ a x, |x| < inner → deriv (f a) x = a) := by
  let bump : ContDiffBump (0 : ℝ) := ⟨inner, outer, hInner, hWidth⟩
  refine ⟨cutoffLine bump δ, ?_, ?_, ?_, ?_⟩
  · intro a
    unfold cutoffLine
    have hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (bump : ℝ → ℝ) := bump.contDiff
    exact (contDiff_const.mul contDiff_id).add (contDiff_const.mul hf)
  · intro a x hx
    exact cutoff_agrees (bump.zero_of_le_dist (by simpa [Real.dist_eq] using hx))
  · intro a b x y hab hx
    apply cutoff_crossing hab ?_ ?_ hx.le
    · intro t
      rw [abs_of_nonneg bump.nonneg]
      exact bump.le_one
    · intro t ht
      exact bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht)
  · intro a x hx
    have hLocal : (bump : ℝ → ℝ) =ᶠ[nhds x] 1 :=
      bump.eventuallyEq_one_of_mem_ball (by simpa [Metric.mem_ball, Real.dist_eq] using hx)
    have hf : cutoffLine bump δ a =ᶠ[nhds x] line δ a := by
      filter_upwards [hLocal] with t ht
      simp [cutoffLine, line, ht]
    rw [hf.deriv_eq]
    have h : HasDerivAt (line δ a) a x := by
      unfold line
      simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul a).add_const (δ*a^2))
    exact h.deriv


theorem smooth_separation_no_triple {inner outer δ : ℝ}
    (hInner : 0 < inner) (hWidth : inner < outer) (hδ : δ ≠ 0) :
    ∃ f : ℝ → ℝ → ℝ,
      (∀ a, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f a)) ∧
      (∀ a x, outer ≤ |x| → f a x = a*x) ∧
      (∀ a b x y, a ≠ b → |δ*(a+b)| < inner →
        (f a x = y ∧ f b x = y ↔ x = -δ*(a+b) ∧ y = -δ*a*b)) ∧
      (∀ a x, |x| < inner → deriv (f a) x = a) ∧
      ∀ a b c x y, a ≠ b → a ≠ c → b ≠ c →
        |δ*(a+b)| < inner → |δ*(a+c)| < inner →
        ¬ (f a x = y ∧ f b x = y ∧ f c x = y) := by
  obtain ⟨f, hs, hOuter, hPair, hDeriv⟩ := smooth_local_separation (δ := δ) hInner hWidth
  refine ⟨f, hs, hOuter, hPair, hDeriv, ?_⟩
  intro a b c x y hab hac hbc hSizeB hSizeC ⟨ha,hb,hc⟩
  have hB := ((hPair a b x y hab hSizeB).mp ⟨ha,hb⟩).1
  have hC := ((hPair a c x y hac hSizeC).mp ⟨ha,hc⟩).1
  have hz : δ*(b-c) = 0 := by linear_combination hB-hC
  exact hbc (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hδ))

end SeparatedLines

#print axioms SeparatedLines.unique_crossing
#print axioms SeparatedLines.no_triple
#print axioms SeparatedLines.crossing_within

#print axioms SeparatedLines.cutoff_crossing

#print axioms SeparatedLines.smooth_local_separation

#print axioms SeparatedLines.smooth_separation_no_triple
