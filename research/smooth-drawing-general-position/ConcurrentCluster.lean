import SmoothChartPerturbation
import CommonPatchIntervals
import PatchedFamilyCrossings
import FiniteArcIsolation

open Filter Set
open scoped Topology

namespace ConcurrentCluster
open ArcPatchConstruction

theorem resolve {I : Type*} [Fintype I]
    (x y : I → ℝ → ℝ) (a dx dy : I → ℝ) {p q : ℝ} {excluded : Set (ℝ × ℝ)}
    (ha : ∀ i, a i ∈ Ioo (0 : ℝ) 1)
    (hx : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (x i))
    (hy : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (y i))
    (hdx : ∀ i, HasDerivAt (x i) (dx i) (a i))
    (hdy : ∀ i, HasDerivAt (y i) (dy i) (a i))
    (hp : ∀ i, x i (a i) = p) (hq : ∀ i, y i (a i) = q)
    (hn : ∀ i, (dx i, dy i) ≠ (0 : ℝ × ℝ))
    (ht : ∀ i j, i ≠ j → dx i * dy j - dy i * dx j ≠ 0)
    (hInj : ∀ i, InjOn (fun t => (x i t,y i t)) (Icc 0 1))
    (hRegular : ∀ i t, t ∈ Icc (0 : ℝ) 1 → deriv (fun v => (x i v,y i v)) t ≠ 0)
    (hOld : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      (x i t,y i t) = (x j u,y j u) → (t,u) = (a i,a j))
    (hExcluded : IsCompact excluded) (hNotMem : (p,q) ∉ excluded) :
    ∃ (s r ε : ℝ) (g : I → ℝ → ℝ)
      (arc : ∀ i, Result p q s r (Metric.ball (p,q) ε) (x i) (y i) (g i)),
      0 < r ∧ 0 < ε ∧ Disjoint (Metric.ball (p,q) ε) excluded ∧
      (∀ i, a i ∈ (arc i).data.patch ∧ (arc i).data.patch ⊆ Ioo 0 1) ∧
      (∀ i t, t ∈ (arc i).data.patch → (arc i).data.old t ∈ Metric.ball (p,q) ε) ∧
      (∀ i j, i ≠ j → ∃! tu : ℝ × ℝ, tu.1 ∈ Icc 0 1 ∧ tu.2 ∈ Icc 0 1 ∧
        (arc i).data.new tu.1 = (arc j).data.new tu.2) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        (arc i).data.new t = (arc j).data.new u → ∀ factor : ℝ,
        deriv (arc i).data.new t ≠ factor • deriv (arc j).data.new u) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
        ¬ ((arc i).data.new t = (arc j).data.new u ∧
           (arc i).data.new t = (arc k).data.new v)) := by
  obtain ⟨s,f,inverse,hF,hFirstDeriv,hSlopes,hLeft,hRight⟩ :=
    SmoothChartPerturbation.exists_global_chart x y a dx dy hx hy hdx hdy hp hq hn ht
  let X (i : I) (t : ℝ) := horizontal p q s (x i t,y i t)
  have hSmoothX (i : I) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (X i) :=
    ((hx i).sub contDiff_const).add (contDiff_const.mul ((hy i).sub contDiff_const))
  have hZero (i : I) : X i (a i) = 0 := by simp [X,horizontal,hp,hq]
  obtain ⟨l,u,limit,hLimit,hWin,hProps,hCoord,hStrip⟩ := CommonPatchIntervals.exists_windows
    (x := X) (P := fun i t => f i (X i t) = y i t-q) ha
    (fun i => (hLeft i).mono fun _ h => h.2) hZero hSmoothX hFirstDeriv
  have hFarPoint (i : I) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hOut : t ∉ Ioo (l i) (u i)) :
      (x i t,y i t) ≠ (p,q) := by
    intro hEq
    have he : t = a i := hInj i ht ⟨(ha i).1.le,(ha i).2.le⟩
      (hEq.trans (Prod.ext (hp i) (hq i)).symm)
    exact hOut (he.symm ▸ ⟨(hWin i).2.1,(hWin i).2.2.1⟩)
  obtain ⟨ε₁,hε₁,_,hIso⟩ := FiniteArcIsolation.exists_isolation
    (fun i t => (x i t,y i t)) (fun v : Empty => nomatch v) (fun i => Ioo (l i) (u i)) (p,q)
    (fun i => ((hx i).prodMk (hy i)).continuous) (fun _ => isOpen_Ioo) hFarPoint (fun v => nomatch v)
  obtain ⟨ε₂,hε₂,hExclude⟩ := LocalArcIsolation.exists_isolating_ball hExcluded hNotMem
  let ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hIsoSub : Metric.ball (p,q) ε ⊆ Metric.ball (p,q) ε₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hExcludeSub : Metric.ball (p,q) ε ⊆ Metric.ball (p,q) ε₂ := Metric.ball_subset_ball (min_le_right _ _)
  have hNearOld (i : I) : ∀ᶠ t in 𝓝 (a i), (x i t,y i t) ∈ Metric.ball (p,q) ε := by
    have hCont := ((hx i).prodMk (hy i)).continuous.continuousAt (x := a i)
    have hMem : (x i (a i),y i (a i)) ∈ Metric.ball (p,q) ε := by
      rw [hp i,hq i]
      exact Metric.mem_ball_self hε
    exact hCont.eventually (Metric.isOpen_ball.eventually_mem hMem)
  have hNearInverse (i : I) : ∀ᶠ z in 𝓝 (0 : ℝ),
      (x i (inverse i z),y i (inverse i z)) ∈ Metric.ball (p,q) ε := by
    have hCont := (hF i).2.1.continuousAt
    exact hCont.tendsto.eventually (by simpa only [(hF i).2.2.2] using hNearOld i)
  have hNearGraph (i : I) : ∀ᶠ z in 𝓝 (0 : ℝ), liftGraph p q s (f i) z ∈ Metric.ball (p,q) ε := by
    filter_upwards [hNearInverse i,hRight i] with z hNear hRightZ
    have hGraphPoint : liftGraph p q s (f i) z = (x i (inverse i z),y i (inverse i z)) := by
      unfold liftGraph
      rw [hRightZ.2]
      apply Prod.ext
      · dsimp
        linarith only [hRightZ.1]
      · dsimp
        ring
    rwa [hGraphPoint]
  obtain ⟨δ,hδ,hδAll⟩ := Metric.eventually_nhds_iff_ball.mp (eventually_all.mpr hNearGraph)
  let cap := min limit (min (ε/2) δ)
  let height := ε / (2*(1+|s|))
  have hCap : 0 < cap := lt_min hLimit (lt_min (by positivity) hδ)
  have hHeight : 0 < height := by dsimp [height]; positivity
  obtain ⟨r,g,hr,hRCap,hG,hKeep,hVertical,hPair,hTan,hTriple⟩ :=
    SmoothFamilySeparation.separate_finite_graphs_in_box f (fun i => (hF i).1)
      (fun i => (hF i).2.2.1) hSlopes hCap hHeight
  have hrLimit : r < limit := hRCap.trans_le (min_le_left _ _)
  have hrHalf : r < ε/2 := hRCap.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hrδ : r < δ := hRCap.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hgNear (i : I) : MapsTo (liftGraph p q s (g i)) (Ioo (-r) r) (Metric.ball (p,q) ε) := by
    intro z hz
    have hZ : |z| < ε/2 := (abs_lt.mpr hz).trans hrHalf
    have hV : |g i z| * (2*(1+|s|)) < ε :=
      (lt_div_iff₀ (by positivity : 0 < 2*(1+|s|))).mp
        (hVertical i z ⟨hz.1.le,hz.2.le⟩)
    have hVm : 0 ≤ |s| * |g i z| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp only [Real.dist_eq,liftGraph]
    have h1 : p+z-s*g i z-p = z-s*g i z := by ring
    have h2 : q+g i z-q = g i z := by ring
    rw [h1,h2]
    refine ⟨(abs_sub _ _).trans_lt ?_,?_⟩
    · rw [abs_mul]
      nlinarith [abs_nonneg (g i z)]
    · nlinarith [abs_nonneg (g i z)]
  have individual (i : I) :
      ∃ result : Result p q s r (Metric.ball (p,q) ε) (x i) (y i) (g i),
        result.data.chart = Icc (l i) (u i) := by
    apply ArcPatchConstruction.exists_patch_in_chart (hx i) (hy i) (hG i) (hInj i) (hRegular i)
      (l := l i) (a := a i) (u := u i) (fun t ht => ?_) hr
      (hStrip r ⟨hr,hrLimit⟩ i) (hCoord i) (fun t ht => (hProps i t ht).2)
      (fun t ht => (hProps i t ht).1) (hKeep i) (hgNear i) (fun t ht hm => ?_)
    · exact ⟨(hWin i).1.le.trans ht.1,ht.2.trans (hWin i).2.2.2.le⟩
    · exact ht.2 (Ioo_subset_Icc_self (hIso i t ht.1 (hIsoSub hm)))
  choose arc hArcChart using individual
  have hArcLeft (i : I) : a i ∈ (arc i).data.chart := by
    rw [hArcChart]
    exact ⟨(hWin i).2.1.le,(hWin i).2.2.1.le⟩
  have hAt (i : I) : a i ∈ (arc i).data.patch := by
    apply ((arc i).data.patch_iff (a i) (by rw [(arc i).domain_eq]; exact Ioo_subset_Icc_self (ha i))).2
    refine ⟨hArcLeft i,?_⟩
    rw [(arc i).old_eq]
    change X i (a i) ∈ Ioo (-r) r
    rw [hZero]
    exact ⟨neg_lt_zero.mpr hr,hr⟩
  have hOld' (i j : I) (hij : i ≠ j) (t : ℝ) (ht : t ∈ (arc i).data.domain)
      (v : ℝ) (hv : v ∈ (arc j).data.domain)
      (h : (arc i).data.old t = (arc j).data.old v) : (t,v) = (a i,a j) := by
    rw [(arc i).domain_eq] at ht
    rw [(arc j).domain_eq] at hv
    rw [(arc i).old_eq,(arc j).old_eq] at h
    exact hOld i j hij t ht v hv h
  have hSeparated := PatchedFamilyCrossings.separated a arc hAt hOld' hPair hTan
    (fun i j k hij hik hjk z hz => hTriple i j k hij hik hjk z (Ioo_subset_Icc_self hz))
  refine ⟨s,r,ε,g,arc,hr,hε,Disjoint.mono_left hExcludeSub hExclude,?_,?_,hSeparated⟩
  · intro i
    refine ⟨hAt i,?_⟩
    intro t ht
    have hChartT := (((arc i).data.patch_iff t ((arc i).data.in_domain ht)).mp ht).1
    rw [hArcChart] at hChartT
    exact ⟨(hWin i).1.trans_le hChartT.1,hChartT.2.trans_lt (hWin i).2.2.2⟩
  · intro i t ht
    obtain ⟨hChartT,hStripT⟩ := ((arc i).data.patch_iff t ((arc i).data.in_domain ht)).mp ht
    rw [hArcChart] at hChartT
    rw [(arc i).old_eq] at hStripT
    change X i t ∈ Ioo (-r) r at hStripT
    have hOldNear := hδAll (X i t)
      (by simpa [Metric.mem_ball,Real.dist_eq] using (abs_lt.mpr hStripT).trans hrδ) i
    have hEq : liftGraph p q s (f i) (X i t) = (x i t,y i t) := by
      unfold liftGraph
      rw [(hProps i t hChartT).1]
      apply Prod.ext <;> dsimp [X,horizontal] <;> ring
    simpa only [(arc i).old_eq,hEq] using hOldNear

end ConcurrentCluster
#print axioms ConcurrentCluster.resolve
