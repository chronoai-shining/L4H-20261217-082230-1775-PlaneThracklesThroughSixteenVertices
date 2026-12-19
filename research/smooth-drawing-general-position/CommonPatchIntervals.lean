import LocalPatchInterval

open Filter Set
open scoped Topology

namespace CommonPatchIntervals

/-- Choose one monotonicity window for each arc and a common positive upper
bound on strip width, while respecting any given property near the original
crossing parameter. -/
theorem exists_windows {I : Type*} [Finite I] {x : I → ℝ → ℝ} {a : I → ℝ}
    {P : I → ℝ → Prop}
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hP : ∀ i, ∀ᶠ t in 𝓝 (a i), P i t)
    (hZero : ∀ i, x i (a i) = 0)
    (hSmooth : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (x i))
    (hReg : ∀ i, deriv (x i) (a i) ≠ 0) :
    ∃ l u : I → ℝ, ∃ limit > 0,
      (∀ i, 0 < l i ∧ l i < a i ∧ a i < u i ∧ u i < 1) ∧
      (∀ i t, t ∈ Icc (l i) (u i) → P i t ∧ deriv (x i) t ≠ 0) ∧
      (∀ i, InjOn (x i) (Icc (l i) (u i))) ∧
      ∀ r ∈ Ioo (0 : ℝ) limit, ∀ i, ∃ L U,
        L ∈ Ioo (l i) (a i) ∧ U ∈ Ioo (a i) (u i) ∧
        |x i L| = r ∧ |x i U| = r ∧
        (∀ t ∈ Icc (l i) (u i), t ∈ Ioo L U ↔ x i t ∈ Ioo (-r) r) ∧
        (∀ z ∈ Ioo (-r) r, ∃ t ∈ Ioo L U, x i t = z) := by
  have individual (i : I) :
      ∃ d > 0, 0 < a i-d ∧ a i+d < 1 ∧
        (∀ t ∈ Icc (a i-d) (a i+d), P i t ∧ deriv (x i) t ≠ 0) ∧
        (StrictMonoOn (x i) (Icc (a i-d) (a i+d)) ∨
          StrictAntiOn (x i) (Icc (a i-d) (a i+d))) := by
    obtain ⟨e,he,hE⟩ := Metric.eventually_nhds_iff_ball.mp (hP i)
    have hCap : 0 < min e (min (a i) (1-a i)) :=
      lt_min he (lt_min (ha i).1 (sub_pos.mpr (ha i).2))
    obtain ⟨d,hd,hSmall,hNZ,hMono⟩ := LocalPatchInterval.monotone_nhds
      (hSmooth i) (hReg i) hCap
    have hB := hSmall.trans_le (min_le_right e (min (a i) (1-a i)))
    refine ⟨d,hd,sub_pos.mpr (hB.trans_le (min_le_left _ _)),?_,?_,hMono⟩
    · have hh := hB.trans_le (min_le_right (a i) (1-a i))
      linarith
    · intro t ht
      refine ⟨hE t ?_,hNZ t ht⟩
      rw [Metric.mem_ball,Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩).trans_lt
        (hSmall.trans_le (min_le_left _ _))
  choose d hd hl hu hProperties hMono using individual
  let l (i : I) := a i-d i
  let u (i : I) := a i+d i
  have hA (i : I) : a i ∈ Ioo (l i) (u i) := by
    exact ⟨sub_lt_self _ (hd i),lt_add_of_pos_right _ (hd i)⟩
  have hAvailable (i : I) := LocalPatchInterval.strip_intervals
    (hA i) (hZero i) (hSmooth i).continuous.continuousOn (hMono i)
  choose upper hUpper hAvailable using hAvailable
  have hAll : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ i, r < upper i :=
    eventually_all.mpr (fun i => eventually_lt_nhds (hUpper i))
  obtain ⟨limit,hlimit,hL⟩ := Metric.eventually_nhds_iff_ball.mp hAll
  refine ⟨l,u,limit,hlimit,fun i => ⟨hl i,(hA i).1,(hA i).2,hu i⟩,
    hProperties,?_,?_⟩
  · intro i
    rcases hMono i with h | h
    · exact h.injOn
    · exact h.injOn
  · intro r hr i
    have hrUpper := hL r (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hr.1] using hr.2) i
    exact hAvailable i r ⟨hr.1,hrUpper⟩

end CommonPatchIntervals

#print axioms CommonPatchIntervals.exists_windows
