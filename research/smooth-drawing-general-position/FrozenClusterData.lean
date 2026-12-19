import Target
import SmoothCrossingData
import ConcurrentCluster

open Filter Set
open scoped Topology

namespace FrozenClusterData

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

def incident (c : Fin m → ℝ → P30) (z : P30) :=
  {i : Fin m // ∃ t ∈ Icc (0 : ℝ) 1, c i t = z}

noncomputable def parameter {c : Fin m → ℝ → P30} {z : P30}
    (i : incident c z) : ℝ := Classical.choose i.property

theorem parameter_mem {z : P30} (i : incident c z) :
    parameter i ∈ Icc (0 : ℝ) 1 := (Classical.choose_spec i.property).1

theorem parameter_eq {z : P30} (i : incident c z) :
    c i.val (parameter i) = z := (Classical.choose_spec i.property).2

theorem parameter_interior {z : P30} (h : drawing30 p a b c)
    (hz : ∀ v, z ≠ p v) (i : incident c z) : parameter i ∈ Ioo (0 : ℝ) 1 := by
  have hm := parameter_mem i
  have he := parameter_eq i
  have h₀ : parameter i ≠ 0 := by
    intro heq
    rw [heq,(h.2.2.2.1 i.val).1] at he
    exact hz _ he.symm
  have h₁ : parameter i ≠ 1 := by
    intro heq
    rw [heq,(h.2.2.2.1 i.val).2.1] at he
    exact hz _ he.symm
  exact ⟨lt_of_le_of_ne hm.1 h₀.symm,lt_of_le_of_ne hm.2 h₁⟩

def excluded (p : Fin n → P30) (c : Fin m → ℝ → P30) (z : P30) : Set P30 :=
  Set.range p ∪ ⋃ i : {j : Fin m // ¬∃ t ∈ Icc (0 : ℝ) 1, c j t = z},
    c i.val '' Icc (0 : ℝ) 1

theorem excluded_compact {z : P30} (h : drawing30 p a b c) : IsCompact (excluded p c z) := by
  unfold excluded
  apply (Set.finite_range p).isCompact.union
  apply isCompact_iUnion
  intro i
  exact isCompact_Icc.image (h.2.2.2.1 i.val).2.2.1.continuous

theorem not_mem_excluded {z : P30} (hz : ∀ v, z ≠ p v) : z ∉ excluded p c z := by
  rintro (⟨v,hv⟩ | h)
  · exact hz v hv.symm
  · obtain ⟨i,t,ht,he⟩ := Set.mem_iUnion.mp h
    exact i.property ⟨t,ht,he⟩

theorem excluded_edge {z : P30} {i : Fin m} (hi : ¬∃ t ∈ Icc (0 : ℝ) 1, c i t = z)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c i t ∈ excluded p c z :=
  Or.inr (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,t,ht,rfl⟩)

theorem parameter_pair_unique {z : P30} (h : drawing30 p a b c)
    (i j : incident c z) (hij : i ≠ j) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (he : c i.val t = c j.val u) : (t,u) = (parameter i,parameter j) := by
  have hi : i.val ≠ j.val := fun he => hij (Subtype.ext he)
  obtain ⟨w,_,hUnique⟩ := (h.2.2.2.2 i.val j.val hi).1
  exact (hUnique (t,u) ⟨ht,hu,he⟩).trans
    (hUnique (parameter i,parameter j) ⟨parameter_mem i,parameter_mem j,
      (parameter_eq i).trans (parameter_eq j).symm⟩).symm

end FrozenClusterData

#print axioms FrozenClusterData.parameter_interior
#print axioms FrozenClusterData.excluded_compact
#print axioms FrozenClusterData.parameter_pair_unique
