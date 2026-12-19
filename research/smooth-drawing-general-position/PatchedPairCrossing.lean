import Mathlib.Data.Set.Function
import Mathlib.Tactic

open Set

namespace PatchedPairCrossing

variable {A B C : Type*}

structure ArcPatch (coordinate : B → C) (strip : Set C) (near : Set B) where
  domain : Set A
  chart : Set A
  patch : Set A
  old : A → B
  new : A → B
  graph : C → B
  in_domain : patch ⊆ domain
  patch_iff : ∀ t ∈ domain, t ∈ patch ↔ t ∈ chart ∧ coordinate (old t) ∈ strip
  same : ∀ t ∉ patch, new t = old t
  preserve : ∀ t, coordinate (new t) = coordinate (old t)
  near_patch : MapsTo new patch near
  far_chart : MapsTo old (domain \ chart) nearᶜ
  graph_eq : ∀ t ∈ patch, new t = graph (coordinate (new t))
  coordinate_inj : InjOn (coordinate ∘ old) patch
  parameter_exists : ∀ z ∈ strip, ∃ t ∈ patch, coordinate (old t) = z

private theorem patch_at_crossing {coordinate : B → C} {strip : Set C} {near : Set B}
    (a b : ArcPatch (A := A) coordinate strip near)
    {t u : A} (ht : t ∈ a.patch) (hu : u ∈ b.domain) (he : a.new t = b.new u) :
    u ∈ b.patch := by
  by_contra hn
  have hZ := ((a.patch_iff t (a.in_domain ht)).1 ht).2
  have hNZ : b.new u ∈ near := he ▸ a.near_patch ht
  have hChart : u ∈ b.chart := by
    by_contra hFar
    exact b.far_chart (show u ∈ b.domain \ b.chart from ⟨hu, hFar⟩)
      (by simpa only [b.same u hn] using hNZ)
  apply hn
  apply (b.patch_iff u hu).2
  refine ⟨hChart, ?_⟩
  rwa [← b.preserve u, ← he, a.preserve t]

theorem crossing_in_patches {coordinate : B → C} {strip : Set C} {near : Set B}
    (a b : ArcPatch (A := A) coordinate strip near)
    {t₀ u₀ v w : A} (ht₀ : t₀ ∈ a.patch)
    (hold : ∀ t ∈ a.domain, ∀ u ∈ b.domain, a.old t = b.old u → (t,u) = (t₀,u₀))
    (hv : v ∈ a.domain) (hw : w ∈ b.domain) (he : a.new v = b.new w) :
    v ∈ a.patch ∧ w ∈ b.patch := by
  have hvP : v ∈ a.patch := by
    by_contra hnv
    have hnw : w ∉ b.patch := fun h => hnv (patch_at_crossing b a h hv he.symm)
    have hOriginal := hold v hv w hw (by simpa only [a.same v hnv,b.same w hnw] using he)
    have hvEq : v = t₀ := congrArg Prod.fst hOriginal
    exact hnv (hvEq.symm ▸ ht₀)
  exact ⟨hvP,patch_at_crossing a b hvP hw he⟩

/-- If the unique original crossing lies in the patch and the two edited
graphs intersect once in the strip, the edited parametrized arcs also
intersect once on their domains. -/
theorem existsUnique_after_patch {coordinate : B → C} {strip : Set C} {near : Set B}
    (a b : ArcPatch (A := A) coordinate strip near)
    {t₀ u₀ : A} (ht₀ : t₀ ∈ a.patch)
    (hold : ∀ t ∈ a.domain, ∀ u ∈ b.domain, a.old t = b.old u → (t,u) = (t₀,u₀))
    (hgraph : ∃! z, z ∈ strip ∧ a.graph z = b.graph z) :
    ∃! tu : A × A, tu.1 ∈ a.domain ∧ tu.2 ∈ b.domain ∧ a.new tu.1 = b.new tu.2 := by
  obtain ⟨z, hz, hUnique⟩ := hgraph
  obtain ⟨t, ht, hzt⟩ := a.parameter_exists z hz.1
  obtain ⟨u, hu, hzu⟩ := b.parameter_exists z hz.1
  have htGraph : a.new t = a.graph z := by
    rw [a.graph_eq t ht, a.preserve t, hzt]
  have huGraph : b.new u = b.graph z := by
    rw [b.graph_eq u hu, b.preserve u, hzu]
  refine ⟨(t,u),⟨a.in_domain ht,b.in_domain hu,htGraph.trans (hz.2.trans huGraph.symm)⟩,?_⟩
  rintro ⟨v,w⟩ ⟨hv,hw,he⟩
  obtain ⟨hvP,hwP⟩ := crossing_in_patches a b ht₀ hold hv hw he
  have hSameZ : coordinate (a.new v) = coordinate (b.new w) := congrArg coordinate he
  have hvz : coordinate (a.new v) = z := by
    apply hUnique
    refine ⟨?_,?_⟩
    · rw [a.preserve]
      exact ((a.patch_iff v hv).mp hvP).2
    · rw [hSameZ]
      calc
        a.graph (coordinate (b.new w)) = a.graph (coordinate (a.new v)) := by rw [hSameZ]
        _ = a.new v := (a.graph_eq v hvP).symm
        _ = b.new w := he
        _ = _ := b.graph_eq w hwP
  have hwz := hSameZ.symm.trans hvz
  apply Prod.ext
  · apply a.coordinate_inj hvP ht
    exact ((a.preserve v).symm.trans hvz).trans hzt.symm
  · apply b.coordinate_inj hwP hu
    exact ((b.preserve w).symm.trans hwz).trans hzu.symm

end PatchedPairCrossing

#print axioms PatchedPairCrossing.existsUnique_after_patch
