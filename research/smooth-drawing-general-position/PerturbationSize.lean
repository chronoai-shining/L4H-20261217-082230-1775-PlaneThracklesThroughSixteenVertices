import Mathlib.Tactic

namespace PerturbationSize

theorem exists_shift {inner M K ρ : ℝ} (hInner : 0 < inner)
    (hM : 0 < M) (hK : 0 < K) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a b : ℝ, |a| ≤ M → |b| ≤ M →
      2 * |δ*(a+b)| ≤ inner / 2 ∧ |δ*(a^2-b^2)| * K ≤ ρ / 4 := by
  let δ := min (inner / (8*M)) (ρ / (8*M^2*K))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro a b ha hb
  have hSum : |a+b| ≤ 2*M := (abs_add_le a b).trans (by linarith)
  have hA : a^2 ≤ M^2 := by
    have h := mul_le_mul ha ha (abs_nonneg a) hM.le
    nlinarith [sq_abs a]
  have hB : b^2 ≤ M^2 := by
    have h := mul_le_mul hb hb (abs_nonneg b) hM.le
    nlinarith [sq_abs b]
  have hDiff : |a^2-b^2| ≤ 2*M^2 := by
    have h := abs_sub (a^2) (b^2)
    rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg (sq_nonneg b)] at h
    nlinarith
  have hL : δ * (8*M) ≤ inner :=
    (le_div_iff₀ (by positivity : 0 < 8*M)).mp (min_le_left _ _)
  have hR : δ * (8*M^2*K) ≤ ρ :=
    (le_div_iff₀ (by positivity : 0 < 8*M^2*K)).mp (min_le_right _ _)
  constructor
  · rw [abs_mul, abs_of_pos hδ]
    nlinarith [mul_le_mul_of_nonneg_left hSum hδ.le]
  · rw [abs_mul, abs_of_pos hδ]
    have h := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hDiff hδ.le) hK.le
    nlinarith


theorem finite_slope_bounds {I : Type*} [Fintype I] (a : I → ℝ)
    (hInjective : Function.Injective a) :
    ∃ M ρ : ℝ, 0 < M ∧ 0 < ρ ∧ (∀ i, |a i| ≤ M) ∧
      (∀ i j, i ≠ j → ρ ≤ |a i-a j|) := by
  classical
  let M := 1 + ∑ i, |a i|
  have hM : 0 < M := by
    have h := Finset.sum_nonneg (fun (i : I) _ => abs_nonneg (a i)) (s := Finset.univ)
    dsimp [M]
    linarith
  have hBounds (i : I) : |a i| ≤ M := by
    have h := Finset.single_le_sum (fun (j : I) _ => abs_nonneg (a j)) (Finset.mem_univ i)
    dsimp [M]
    linarith
  let T : Finset (I × I) := Finset.univ.filter fun p => p.1 ≠ p.2
  by_cases hT : T.Nonempty
  · let gap : I × I → ℝ := fun p => |a p.1 - a p.2|
    obtain ⟨p,hp,hMin⟩ := T.exists_min_image gap hT
    have hpNe : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hPositive : 0 < gap p :=
      abs_pos.mpr (sub_ne_zero.mpr (fun h => hpNe (hInjective h)))
    refine ⟨M,gap p,hM,hPositive,hBounds,?_⟩
    intro i j hij
    exact hMin (i,j) (by simp [T,hij])
  · refine ⟨M,1,hM,zero_lt_one,hBounds,?_⟩
    intro i j hij
    exact (hT ⟨(i,j),by simp [T,hij]⟩).elim

end PerturbationSize

#print axioms PerturbationSize.exists_shift

#print axioms PerturbationSize.finite_slope_bounds
