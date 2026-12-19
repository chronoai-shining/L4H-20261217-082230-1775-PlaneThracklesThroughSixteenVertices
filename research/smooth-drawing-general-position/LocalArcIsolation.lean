import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Tactic

open Filter Set
open scoped Topology

namespace LocalArcIsolation

/-- A compact set of points away from a proposed crossing misses some open
ball about that crossing. -/
theorem exists_isolating_ball {E : Type*} [MetricSpace E] {excluded : Set E}
    (hCompact : IsCompact excluded) {p : E} (hp : p ∉ excluded) :
    ∃ r > 0, Disjoint (Metric.ball p r) excluded := by
  have hNeighborhood : excludedᶜ ∈ 𝓝 p := hCompact.isClosed.isOpen_compl.mem_nhds hp
  obtain ⟨r,hr,hInside⟩ := Metric.mem_nhds_iff.mp hNeighborhood
  exact ⟨r,hr,Set.disjoint_left.mpr (fun _ hx hy => hInside hx hy)⟩

/-- A change supported inside the chart preserves injectivity if it preserves
an injective chart coordinate and its new image avoids the far part. -/
theorem injective_after_patch {S E C : Type*} {domain chart patch : Set S}
    {near : Set E} {original edited : S → E} {coordinate : E → C}
    (hPatch : patch ⊆ chart) (hOld : InjOn original domain)
    (hCoord : InjOn (coordinate ∘ original) chart)
    (hPres : ∀ t ∈ chart, coordinate (edited t) = coordinate (original t))
    (hSame : ∀ t ∉ patch, edited t = original t)
    (hImage : MapsTo edited patch near)
    (hFar : MapsTo original (domain \ chart) nearᶜ) :
    InjOn edited domain := by
  intro t ht u hu he
  have hWithin (v w : S) (hv : v ∈ patch) (hw : w ∈ domain)
      (heq : edited v = edited w) : v = w := by
    have hvChart := hPatch hv
    have hwChart : w ∈ chart := by
      by_contra h
      have hnPatch : w ∉ patch := fun hh => h (hPatch hh)
      have hnNear := hFar (show w ∈ domain \ chart from ⟨hw,h⟩)
      have hNear := hImage hv
      exact hnNear (by simpa only [heq,hSame w hnPatch] using hNear)
    apply hCoord hvChart hwChart
    exact (hPres v hvChart).symm.trans ((congrArg coordinate heq).trans (hPres w hwChart))
  by_cases htPatch : t ∈ patch
  · exact hWithin t u htPatch hu he
  by_cases huPatch : u ∈ patch
  · exact (hWithin u t huPatch ht he.symm).symm
  · exact hOld ht hu (by simpa only [hSame t htPatch,hSame u huPatch] using he)

end LocalArcIsolation

#print axioms LocalArcIsolation.exists_isolating_ball
#print axioms LocalArcIsolation.injective_after_patch
