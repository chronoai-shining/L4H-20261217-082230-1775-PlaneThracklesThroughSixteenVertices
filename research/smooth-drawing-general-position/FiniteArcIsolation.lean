import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic

open Filter Set
open scoped Topology

namespace FiniteArcIsolation

/-- A finite set of arc pieces and vertices that miss the crossing point
can all be excluded from the same neighborhood. -/
theorem exists_isolation {I V E : Type*} [Finite I] [Finite V] [MetricSpace E]
    (arcs : I → ℝ → E) (points : V → E) (localWindows : I → Set ℝ) (p : E)
    (hArc : ∀ i, Continuous (arcs i)) (hWindow : ∀ i, IsOpen (localWindows i))
    (hFar : ∀ i t, t ∈ Icc (0 : ℝ) 1 → t ∉ localWindows i → arcs i t ≠ p)
    (hVertices : ∀ v, points v ≠ p) :
    ∃ r > 0, (∀ v, points v ∉ Metric.ball p r) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → arcs i t ∈ Metric.ball p r → t ∈ localWindows i := by
  let pieces (i : I) := arcs i '' (Icc (0 : ℝ) 1 \ localWindows i)
  let excluded := Set.range points ∪ ⋃ i, pieces i
  have hCompact (i : I) : IsCompact (pieces i) :=
    (isCompact_Icc.diff (hWindow i)).image (hArc i)
  have hC : IsCompact excluded := (Set.finite_range points).isCompact.union
    (isCompact_iUnion hCompact)
  have hP : p ∉ excluded := by
    intro hp
    rcases hp with ⟨v,hv⟩ | hp
    · exact hVertices v hv
    · obtain ⟨i,t,ht,heq⟩ := mem_iUnion.mp hp
      exact hFar i t ht.1 ht.2 heq
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hC.isClosed.isOpen_compl.mem_nhds hP)
  refine ⟨r,hr,?_,?_⟩
  · intro v hv
    exact hR hv (Or.inl (Set.mem_range_self v))
  · intro i t ht hIn
    by_contra hOut
    exact hR hIn (Or.inr (mem_iUnion.mpr ⟨i,t,⟨ht,hOut⟩,rfl⟩))

end FiniteArcIsolation

#print axioms FiniteArcIsolation.exists_isolation
