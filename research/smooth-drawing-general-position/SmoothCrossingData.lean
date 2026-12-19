import Target
import Mathlib.Tactic

namespace SmoothCrossingData

variable {n m : ℕ} {points : Fin n → P30} {tail head : Fin m → Fin n}
variable {curves : Fin m → ℝ → P30}

def isCrossing (curves : Fin m → ℝ → P30) (i j : Fin m) (x : ℝ × ℝ) : Prop :=
  x.1 ∈ Set.Icc 0 1 ∧ x.2 ∈ Set.Icc 0 1 ∧ curves i x.1 = curves j x.2

noncomputable def parameters (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) : ℝ × ℝ :=
  Classical.choose (h.2.2.2.2 i j hij).1

theorem parameters_spec (h : drawing30 points tail head curves) (i j : Fin m) (hij : i ≠ j) :
    isCrossing curves i j (parameters h i j hij) :=
  (Classical.choose_spec (h.2.2.2.2 i j hij).1).1

theorem crossing_unique (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) (x : ℝ × ℝ) (hx : isCrossing curves i j x) :
    x = parameters h i j hij :=
  (Classical.choose_spec (h.2.2.2.2 i j hij).1).2 x hx

theorem parameters_swap (h : drawing30 points tail head curves) (i j : Fin m) (hij : i ≠ j) :
    (parameters h i j hij).swap = parameters h j i hij.symm := by
  obtain ⟨h₁,h₂,h₃⟩ := parameters_spec h i j hij
  exact crossing_unique h j i hij.symm _ ⟨h₂,h₁,h₃.symm⟩

def determinant (p q : ℝ × ℝ) : ℝ :=
  p.1 * q.2 - p.2 * q.1

theorem determinant_swap (p q : ℝ × ℝ) : determinant q p = -determinant p q := by
  unfold determinant
  ring

theorem determinant_ne_zero {p q : ℝ × ℝ} (hq : q ≠ 0) (hpq : ∀ r : ℝ, p ≠ r • q) :
    determinant p q ≠ 0 := by
  intro hdet
  unfold determinant at hdet
  by_cases hx : q.1 = 0
  · have hy : q.2 ≠ 0 := by
      intro hy
      exact hq (Prod.ext hx hy)
    have hp : p.1 = 0 := by simpa [hx, hy] using sub_eq_zero.mp hdet
    apply hpq (p.2 / q.2)
    apply Prod.ext
    · simp [hx, hp]
    · change p.2 = p.2 / q.2 * q.2
      field_simp
  · apply hpq (p.1 / q.1)
    apply Prod.ext
    · change p.1 = p.1 / q.1 * q.1
      field_simp
    · change p.2 = p.1 / q.1 * q.2
      field_simp
      linarith

noncomputable def crossingDet (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) : ℝ :=
  determinant (deriv (curves i) (parameters h i j hij).1)
    (deriv (curves j) (parameters h i j hij).2)

theorem crossing_det_antisymm (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) : crossingDet h j i hij.symm = -crossingDet h i j hij := by
  unfold crossingDet
  rw [← parameters_swap h i j hij]
  exact determinant_swap _ _

theorem crossing_det_nonzero (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) : crossingDet h i j hij ≠ 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := parameters_spec h i j hij
  apply determinant_ne_zero
  · exact (h.2.2.2.1 j).2.2.2.2.1 _ h₂
  · exact (h.2.2.2.2 i j hij).2 _ h₁ _ h₂ h₃

noncomputable def crossingSign (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) : ℤ :=
  if crossingDet h i j hij > 0 then 1 else -1

theorem crossing_sign_antisymm (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) : crossingSign h j i hij.symm = -crossingSign h i j hij := by
  unfold crossingSign
  rw [crossing_det_antisymm h i j hij]
  rcases lt_or_gt_of_ne (crossing_det_nonzero h i j hij) with hn | hp
  · simp [hn.not_gt, neg_pos.mpr hn]
  · simp [hp, (neg_neg_of_pos hp).not_gt]


def disjointEdges (tail head : Fin m → Fin n) (i j : Fin m) : Prop :=
  tail i ≠ tail j ∧ tail i ≠ head j ∧ head i ≠ tail j ∧ head i ≠ head j

theorem disjointEdges.symm {i j : Fin m} (h : disjointEdges tail head i j) :
    disjointEdges tail head j i :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

private theorem vertex_at_boundary (h : drawing30 points tail head curves) (j : Fin m)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (v : Fin n) (hv : curves j t = points v) :
    v = tail j ∨ v = head j := by
  by_cases h0 : t = 0
  · left
    rw [h0, (h.2.2.2.1 j).1] at hv
    exact (h.1 hv).symm
  by_cases h1 : t = 1
  · right
    rw [h1, (h.2.2.2.1 j).2.1] at hv
    exact (h.1 hv).symm
  exact False.elim ((h.2.2.2.1 j).2.2.2.2.2 t
    ⟨lt_of_le_of_ne ht.1 (fun heq => h0 heq.symm), lt_of_le_of_ne ht.2 h1⟩ v hv)

theorem first_parameter_interior (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) (hd : disjointEdges tail head i j) :
    (parameters h i j hij).1 ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨ht,hu,hcross⟩ := parameters_spec h i j hij
  have hl : (parameters h i j hij).1 ≠ 0 := by
    intro ht0
    rw [ht0, (h.2.2.2.1 i).1] at hcross
    rcases vertex_at_boundary h j hu _ hcross.symm with hh | hh
    · exact hd.1 hh
    · exact hd.2.1 hh
  have hr : (parameters h i j hij).1 ≠ 1 := by
    intro ht1
    rw [ht1, (h.2.2.2.1 i).2.1] at hcross
    rcases vertex_at_boundary h j hu _ hcross.symm with hh | hh
    · exact hd.2.2.1 hh
    · exact hd.2.2.2 hh
  exact ⟨lt_of_le_of_ne ht.1 hl.symm, lt_of_le_of_ne ht.2 hr⟩

theorem second_parameter_interior (h : drawing30 points tail head curves) (i j : Fin m)
    (hij : i ≠ j) (hd : disjointEdges tail head i j) :
    (parameters h i j hij).2 ∈ Set.Ioo (0 : ℝ) 1 := by
  change (parameters h i j hij).swap.1 ∈ Set.Ioo (0 : ℝ) 1
  rw [parameters_swap h i j hij]
  exact first_parameter_interior h j i hij.symm hd.symm

def noTripleInteriorCrossings (curves : Fin m → ℝ → P30) : Prop :=
  ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k →
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ u ∈ Set.Ioo (0 : ℝ) 1, ∀ v ∈ Set.Ioo (0 : ℝ) 1,
      curves i t = curves j u → curves i t ≠ curves k v

theorem distinct_crossing_times (h : drawing30 points tail head curves)
    (hGeneral : noTripleInteriorCrossings curves) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdij : disjointEdges tail head i j) (hdik : disjointEdges tail head i k) :
    (parameters h i j hij).1 ≠ (parameters h i k hik).1 := by
  intro hTime
  have hCrossJ := (parameters_spec h i j hij).2.2
  have hCrossK := (parameters_spec h i k hik).2.2
  exact hGeneral i j k hij hik hjk _
    (first_parameter_interior h i j hij hdij) _
    (second_parameter_interior h i j hij hdij) _
    (second_parameter_interior h i k hik hdik) hCrossJ (hTime ▸ hCrossK)

theorem crossing_times_total (h : drawing30 points tail head curves)
    (hGeneral : noTripleInteriorCrossings curves) {i j k : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hdij : disjointEdges tail head i j) (hdik : disjointEdges tail head i k) :
    (parameters h i j hij).1 < (parameters h i k hik).1 ∨
      (parameters h i k hik).1 < (parameters h i j hij).1 :=
  lt_or_gt_of_ne (distinct_crossing_times h hGeneral hij hik hjk hdij hdik)

end SmoothCrossingData

#print axioms SmoothCrossingData.parameters_swap
#print axioms SmoothCrossingData.crossing_sign_antisymm

#print axioms SmoothCrossingData.first_parameter_interior
#print axioms SmoothCrossingData.crossing_times_total
