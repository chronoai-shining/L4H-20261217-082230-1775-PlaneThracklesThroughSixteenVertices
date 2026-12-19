import SmoothArcPatch
import LocalPatchInterval
import PatchedPairCrossing
import LocalArcIsolation
import PatchedTangents

open Filter Set
open scoped Topology

namespace ArcPatchConstruction

def horizontal (p q s : ℝ) (w : ℝ × ℝ) : ℝ :=
  w.1 - p + s*(w.2-q)

def liftGraph (p q s : ℝ) (g : ℝ → ℝ) (z : ℝ) : ℝ × ℝ :=
  (p + z - s*g z, q + g z)

structure Result (p q s r : ℝ) (near : Set (ℝ × ℝ)) (x y g : ℝ → ℝ) where
  data : PatchedPairCrossing.ArcPatch (A := ℝ) (horizontal p q s) (Ioo (-r) r) near
  domain_eq : data.domain = Icc 0 1
  old_eq : data.old = fun t => (x t,y t)
  graph_eq : data.graph = liftGraph p q s g
  smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) data.new
  injective : InjOn data.new data.domain
  regular : ∀ t ∈ data.domain, deriv data.new t ≠ 0
  outside_germ : ∀ t ∉ data.patch, data.new =ᶠ[𝓝 t] data.old
  tangent : ∀ t ∈ data.patch,
    let d := deriv (horizontal p q s ∘ data.old) t
    let a := deriv g (horizontal p q s (data.new t))
    d ≠ 0 ∧ deriv data.new t = (d-s*(a*d),a*d)

theorem exists_patch_in_chart {p q s r l a u : ℝ} {near : Set (ℝ × ℝ)}
    {x y f g : ℝ → ℝ}
    (hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x)
    (hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hInj : InjOn (fun t => (x t,y t)) (Icc 0 1))
    (hReg : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun v => (x v,y v)) t ≠ 0)
    (hDom : Icc l u ⊆ Icc (0 : ℝ) 1)
    (hr : 0 < r)
    (hLocal : ∃ L U, L ∈ Ioo l a ∧ U ∈ Ioo a u ∧
      |horizontal p q s (x L,y L)| = r ∧ |horizontal p q s (x U,y U)| = r ∧
      (∀ t ∈ Icc l u, t ∈ Ioo L U ↔ horizontal p q s (x t,y t) ∈ Ioo (-r) r) ∧
      (∀ z ∈ Ioo (-r) r, ∃ t ∈ Ioo L U, horizontal p q s (x t,y t) = z))
    (hChart : InjOn (fun t => horizontal p q s (x t,y t)) (Icc l u))
    (hRegX : ∀ t ∈ Icc l u, deriv (fun v => horizontal p q s (x v,y v)) t ≠ 0)
    (hGraph : ∀ t ∈ Icc l u, f (horizontal p q s (x t,y t)) = y t-q)
    (hKeep : ∀ z, r / 2 ≤ |z| → g z = f z)
    (hNear : MapsTo (liftGraph p q s g) (Ioo (-r) r) near)
    (hFar : MapsTo (fun t => (x t,y t)) (Icc 0 1 \ Icc l u) nearᶜ) :
    ∃ patch : Result p q s r near x y g, patch.data.chart = Icc l u := by
  obtain ⟨L,U,hL,hU,hXL,hXU,hStrip,hParam⟩ := hLocal
  have hSubset : Icc L U ⊆ Icc l u :=
    fun t ht => ⟨hL.1.le.trans ht.1,ht.2.trans hU.2.le⟩
  have hSub : Ioo L U ⊆ Icc l u := Ioo_subset_Icc_self.trans hSubset
  obtain ⟨c,hSmooth,hGerm,hSecond,hFirst,hRegNew⟩ :=
    SmoothArcPatch.exists_smooth_replacement_with_germs hr hx hy hg
      (fun t ht => hGraph t (hSubset ht)) hKeep hXL hXU
  have hPres (t : ℝ) : horizontal p q s (c t) = horizontal p q s (x t,y t) := hFirst t
  have hLift (t : ℝ) (ht : t ∈ Ioo L U) :
      c t = liftGraph p q s g (horizontal p q s (c t)) := by
    rw [hPres]
    apply Prod.ext
    · have h1 := hFirst t
      have h2 := hSecond t ht
      unfold horizontal liftGraph
      dsimp at *
      rw [h2] at h1
      linarith
    · exact hSecond t ht
  have hSame (t : ℝ) (ht : t ∉ Ioo L U) : c t = (x t,y t) := (hGerm t ht).self_of_nhds
  have hImage : MapsTo c (Ioo L U) near := by
    intro t ht
    rw [hLift t ht, hPres]
    exact hNear ((hStrip t (hSub ht)).1 ht)
  let P : PatchedPairCrossing.ArcPatch (A := ℝ) (horizontal p q s) (Ioo (-r) r) near :=
    { domain := Icc 0 1, chart := Icc l u, patch := Ioo L U
      old := fun t => (x t,y t), new := c, graph := liftGraph p q s g
      in_domain := hSub.trans hDom
      patch_iff := fun t _ => ⟨fun ht => ⟨hSub ht, (hStrip t (hSub ht)).1 ht⟩,
        fun ht => (hStrip t ht.1).2 ht.2⟩
      same := hSame, preserve := hPres, near_patch := hImage, far_chart := hFar
      graph_eq := hLift, coordinate_inj := hChart.mono hSub, parameter_exists := hParam }
  refine ⟨⟨P,rfl,rfl,rfl,hSmooth,?_,?_,hGerm,?_⟩,rfl⟩
  · exact LocalArcIsolation.injective_after_patch (coordinate := horizontal p q s) hSub hInj hChart
      (fun t _ => hPres t) hSame hImage hFar
  · intro t ht
    by_cases hIn : t ∈ Ioo L U
    · exact hRegNew t (hRegX t (hSub hIn))
    · rw [(hGerm t hIn).deriv_eq]
      exact hReg t ht
  · intro t ht
    refine ⟨hRegX t (hSub ht),?_⟩
    let X := fun t => horizontal p q s (x t,y t)
    have hX : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) X :=
      (hx.sub contDiff_const).add (contDiff_const.mul (hy.sub contDiff_const))
    have hDX := (hX.differentiable (by simp) t).hasDerivAt
    have hDG := (hg.differentiable (by simp) (X t)).hasDerivAt
    have hLocalEq : c =ᶠ[𝓝 t] fun v => liftGraph p q s g (X v) := by
      filter_upwards [isOpen_Ioo.eventually_mem ht] with v hv
      simpa [X,hPres v] using hLift v hv
    rw [hLocalEq.deriv_eq]
    have hDeriv := (PatchedTangents.hasDerivAt_graph_lift (p := p) (q := q) (s := s) hDX hDG).deriv
    simpa [P,X,liftGraph,Function.comp_def,hPres t] using hDeriv

theorem exists_patch {p q s r l a u : ℝ} {near : Set (ℝ × ℝ)}
    {x y f g : ℝ → ℝ}
    (hx : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) x)
    (hy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) y)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g)
    (hInj : InjOn (fun t => (x t,y t)) (Icc 0 1))
    (hReg : ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun v => (x v,y v)) t ≠ 0)
    (hDom : Icc l u ⊆ Icc (0 : ℝ) 1)
    (hr : 0 < r)
    (hLocal : ∃ L U, L ∈ Ioo l a ∧ U ∈ Ioo a u ∧
      |horizontal p q s (x L,y L)| = r ∧ |horizontal p q s (x U,y U)| = r ∧
      (∀ t ∈ Icc l u, t ∈ Ioo L U ↔ horizontal p q s (x t,y t) ∈ Ioo (-r) r) ∧
      (∀ z ∈ Ioo (-r) r, ∃ t ∈ Ioo L U, horizontal p q s (x t,y t) = z))
    (hChart : InjOn (fun t => horizontal p q s (x t,y t)) (Icc l u))
    (hRegX : ∀ t ∈ Icc l u, deriv (fun v => horizontal p q s (x v,y v)) t ≠ 0)
    (hGraph : ∀ t ∈ Icc l u, f (horizontal p q s (x t,y t)) = y t-q)
    (hKeep : ∀ z, r / 2 ≤ |z| → g z = f z)
    (hNear : MapsTo (liftGraph p q s g) (Ioo (-r) r) near)
    (hFar : MapsTo (fun t => (x t,y t)) (Icc 0 1 \ Icc l u) nearᶜ) :
    Nonempty (Result p q s r near x y g) := by
  obtain ⟨patch,_⟩ := exists_patch_in_chart hx hy hg hInj hReg hDom hr
    hLocal hChart hRegX hGraph hKeep hNear hFar
  exact ⟨patch⟩

end ArcPatchConstruction

#print axioms ArcPatchConstruction.exists_patch
