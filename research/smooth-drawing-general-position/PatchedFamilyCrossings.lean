import ArcPatchConstruction

open Set

namespace PatchedFamilyCrossings

/-- The graph crossings give exactly one transverse crossing per pair of
patched arcs. Three of these arcs cannot meet at a single point. -/
theorem separated {I : Type*} {p q s r : ℝ} {near : Set (ℝ × ℝ)}
    {x y g : I → ℝ → ℝ} (a : I → ℝ)
    (patch : ∀ i, ArcPatchConstruction.Result p q s r near (x i) (y i) (g i))
    (hAt : ∀ i, a i ∈ (patch i).data.patch)
    (hOld : ∀ i j, i ≠ j → ∀ t ∈ (patch i).data.domain, ∀ u ∈ (patch j).data.domain,
      (patch i).data.old t = (patch j).data.old u → (t,u) = (a i,a j))
    (hCross : ∀ i j, i ≠ j → ∃! z, z ∈ Ioo (-r) r ∧ g i z = g j z)
    (hTan : ∀ i j, i ≠ j → ∀ z ∈ Ioo (-r) r, deriv (g i) z ≠ deriv (g j) z)
    (hTriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ z ∈ Ioo (-r) r,
      ¬ (g i z = g j z ∧ g i z = g k z)) :
    (∀ i j, i ≠ j → ∃! tu : ℝ × ℝ, tu.1 ∈ Icc 0 1 ∧ tu.2 ∈ Icc 0 1 ∧
      (patch i).data.new tu.1 = (patch j).data.new tu.2) ∧
    (∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (patch i).data.new t = (patch j).data.new u → ∀ factor : ℝ,
      deriv (patch i).data.new t ≠ factor • deriv (patch j).data.new u) ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      ¬ ((patch i).data.new t = (patch j).data.new u ∧
         (patch i).data.new t = (patch k).data.new v)) := by
  let coord := ArcPatchConstruction.horizontal p q s
  have hPatches {i j : I} (hij : i ≠ j) {t u : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
      (h : (patch i).data.new t = (patch j).data.new u) :
      t ∈ (patch i).data.patch ∧ u ∈ (patch j).data.patch := by
    apply PatchedPairCrossing.crossing_in_patches (patch i).data (patch j).data (hAt i) (hOld i j hij)
    · simpa only [(patch i).domain_eq] using ht
    · simpa only [(patch j).domain_eq] using hu
    · exact h
  have hStrip {i : I} {t : ℝ} (ht : t ∈ (patch i).data.patch) :
      coord ((patch i).data.new t) ∈ Ioo (-r) r := by
    change ArcPatchConstruction.horizontal p q s ((patch i).data.new t) ∈ Ioo (-r) r
    rw [(patch i).data.preserve t]
    exact (((patch i).data.patch_iff t ((patch i).data.in_domain ht)).mp ht).2
  have hY {i : I} {t : ℝ} (ht : t ∈ (patch i).data.patch) :
      ((patch i).data.new t).2 = q + g i (coord ((patch i).data.new t)) := by
    have hy := congrArg Prod.snd ((patch i).data.graph_eq t ht)
    rw [(patch i).graph_eq] at hy
    exact hy
  refine ⟨?_,?_,?_⟩
  · intro i j hij
    have hGraph : ∃! z, z ∈ Ioo (-r) r ∧ (patch i).data.graph z = (patch j).data.graph z := by
      simp only [(patch i).graph_eq,(patch j).graph_eq]
      obtain ⟨z,hz,huni⟩ := hCross i j hij
      refine ⟨z,⟨hz.1,?_⟩,?_⟩
      · unfold ArcPatchConstruction.liftGraph
        rw [hz.2]
      · intro w hw
        have hy := congrArg Prod.snd hw.2
        change q + g i w = q + g j w at hy
        exact huni w ⟨hw.1,add_left_cancel hy⟩
    simpa only [(patch i).domain_eq,(patch j).domain_eq] using
      PatchedPairCrossing.existsUnique_after_patch (patch i).data (patch j).data (hAt i)
        (hOld i j hij) hGraph
  · intro i j hij t ht u hu hCrossing
    obtain ⟨hIt,hJu⟩ := hPatches hij ht hu hCrossing
    obtain ⟨hDi,hTi⟩ := (patch i).tangent t hIt
    obtain ⟨_,hTj⟩ := (patch j).tangent u hJu
    rw [hTi,hTj,← hCrossing]
    exact PatchedTangents.transverse hDi (hTan i j hij _ (hStrip hIt))
  · intro i j k hij hik hjk t ht u hu v hv ⟨he₁,he₂⟩
    obtain ⟨hi,hj⟩ := hPatches hij ht hu he₁
    obtain ⟨_,hk⟩ := hPatches hik ht hv he₂
    apply hTriple i j k hij hik hjk _ (hStrip hi)
    have hyi := hY hi
    have hyj := hY hj
    have hyk := hY hk
    rw [← he₁] at hyj
    rw [← he₂] at hyk
    exact ⟨add_left_cancel (hyi.symm.trans hyj), add_left_cancel (hyi.symm.trans hyk)⟩

end PatchedFamilyCrossings

#print axioms PatchedFamilyCrossings.separated
