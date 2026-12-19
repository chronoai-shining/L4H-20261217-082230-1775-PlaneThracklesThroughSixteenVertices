import FrozenClusterData

open Filter Set
open scoped Topology

namespace ResolveFrozenCluster
open FrozenClusterData

def tripleAt (c : Fin m → ℝ → P30) (z : P30) : Prop :=
  ∃ i j k : Fin m, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1,
      c i t = z ∧ c j u = z ∧ c k v = z

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n} {c : Fin m → ℝ → P30}

theorem resolve_at {z : P30} (h : drawing30 p a b c) (hz : ∀ v, z ≠ p v) :
    ∃ d : Fin m → ℝ → P30, drawing30 p a b d ∧
      ∀ w, tripleAt d w → tripleAt c w ∧ w ≠ z := by
  classical
  let I := incident c z
  let instI : Fintype I := by
    change Fintype {i : Fin m // ∃ t ∈ Icc (0 : ℝ) 1, c i t = z}
    infer_instance
  let x (i : I) (t : ℝ) := (c i.val t).1
  let y (i : I) (t : ℝ) := (c i.val t).2
  let dx (i : I) := (deriv (c i.val) (parameter i)).1
  let dy (i : I) := (deriv (c i.val) (parameter i)).2
  have hXY (i : I) : (fun t => (x i t,y i t)) = c i.val := by funext t; exact Prod.eta _
  have hSmooth (i : Fin m) := (h.2.2.2.1 i).2.2.1
  have hReg (i : I) : deriv (c i.val) (parameter i) ≠ 0 :=
    (h.2.2.2.1 i.val).2.2.2.2.1 _ (parameter_mem i)
  have hDX (i : I) : HasDerivAt (x i) (dx i) (parameter i) := by
    have hD := ((hSmooth i.val).differentiable (by simp) (parameter i)).hasDerivAt
    simpa [x,dx] using hD.hasFDerivAt.fst.hasDerivAt
  have hDY (i : I) : HasDerivAt (y i) (dy i) (parameter i) := by
    have hD := ((hSmooth i.val).differentiable (by simp) (parameter i)).hasDerivAt
    simpa [y,dy] using hD.hasFDerivAt.snd.hasDerivAt
  have hTrans (i j : I) (hij : i ≠ j) : dx i*dy j - dy i*dx j ≠ 0 := by
    have hDiff : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    exact SmoothCrossingData.determinant_ne_zero (hReg j)
      ((h.2.2.2.2 i.val j.val hDiff).2 _ (parameter_mem i) _ (parameter_mem j)
        ((parameter_eq i).trans (parameter_eq j).symm))
  obtain ⟨s,r,ε,g,arc,_,_,hDisjoint,hPatch,hOldNear,hPair,hTan,hTriple⟩ :=
    ConcurrentCluster.resolve x y parameter dx dy (fun i => parameter_interior h hz i)
      (fun i => (hSmooth i.val).fst) (fun i => (hSmooth i.val).snd) hDX hDY
      (fun i => congrArg Prod.fst (parameter_eq i)) (fun i => congrArg Prod.snd (parameter_eq i))
      (fun i => hReg i) hTrans
      (fun i => by rw [hXY]; exact (h.2.2.2.1 i.val).2.2.2.1)
      (fun i t ht => by rw [hXY]; exact (h.2.2.2.1 i.val).2.2.2.2.1 t ht)
      (fun i j hij t ht u hu he => parameter_pair_unique h i j hij ht hu he)
      (excluded_compact (z := z) h) (not_mem_excluded (c := c) hz)
  let hit (i : Fin m) : Prop := ∃ t ∈ Icc (0 : ℝ) 1, c i t = z
  let d (i : Fin m) : ℝ → P30 := if hi : hit i then (arc ⟨i,hi⟩).data.new else c i
  have hdHit {i : Fin m} (hi : hit i) : d i = (arc ⟨i,hi⟩).data.new := dite_eq_left hi
  have hdMiss {i : Fin m} (hi : ¬hit i) : d i = c i := dite_eq_right hi
  have hOld (i : I) : (arc i).data.old = c i.val := (arc i).old_eq.trans (hXY i)
  have hUnchanged {i : Fin m} (hi : hit i) {t : ℝ} (ht : t ∉ (arc ⟨i,hi⟩).data.patch) :
      d i =ᶠ[𝓝 t] c i := by
    rw [hdHit hi,← hOld ⟨i,hi⟩]
    exact (arc ⟨i,hi⟩).outside_germ t ht
  have hOutsidePair {i j : Fin m} (hj : ¬hit j) {t u : ℝ}
      (hu : u ∈ Icc (0 : ℝ) 1) :
      (d i t = d j u ↔ c i t = c j u) ∧
      (d i t = d j u → d i =ᶠ[𝓝 t] c i) := by
    by_cases hi : hit i
    · have hFar : c j u ∈ excluded p c z := excluded_edge hj hu
      have hBlock (ht : t ∈ (arc ⟨i,hi⟩).data.patch) :
          d i t ≠ d j u ∧ c i t ≠ c j u := by
        have hN := (arc ⟨i,hi⟩).data.near_patch ht
        have hO := hOldNear ⟨i,hi⟩ t ht
        change (arc ⟨i,hi⟩).data.new t ∈ Metric.ball z ε at hN
        change (arc ⟨i,hi⟩).data.old t ∈ Metric.ball z ε at hO
        rw [← hdHit hi] at hN
        rw [hOld (⟨i,hi⟩ : I)] at hO
        rw [hdMiss hj]
        exact ⟨fun hEq => (Set.disjoint_left.mp hDisjoint (hEq ▸ hN)) hFar,
          fun hEq => (Set.disjoint_left.mp hDisjoint (hEq ▸ hO)) hFar⟩
      by_cases ht : t ∈ (arc ⟨i,hi⟩).data.patch
      · exact ⟨iff_of_false (hBlock ht).1 (hBlock ht).2,fun he => ((hBlock ht).1 he).elim⟩
      · exact ⟨by rw [(hUnchanged hi ht).self_of_nhds,hdMiss hj], fun _ => hUnchanged hi ht⟩
    · simp [hdMiss hj,hdMiss hi]
  have hGermPair {i j : Fin m} (hIJ : ¬(hit i ∧ hit j)) {t u : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      (d i t = d j u ↔ c i t = c j u) ∧
      (d i t = d j u → (d i =ᶠ[𝓝 t] c i) ∧ (d j =ᶠ[𝓝 u] c j)) := by
    rcases not_and_or.mp hIJ with hi | hj
    · have hPair := hOutsidePair (i := j) (t := u) hi ht
      exact ⟨⟨fun he => (hPair.1.mp he.symm).symm,fun he => (hPair.1.mpr he.symm).symm⟩,
        fun he => ⟨by rw [hdMiss hi],hPair.2 he.symm⟩⟩
    · have hPair := hOutsidePair (i := i) (t := t) hj hu
      exact ⟨hPair.1,fun he => ⟨hPair.2 he,by rw [hdMiss hj]⟩⟩
  refine ⟨d,⟨h.1,h.2.1,h.2.2.1,?_,?_⟩,?_⟩
  · intro i
    by_cases hi : hit i
    · let ii : I := ⟨i,hi⟩
      have hpSub := (hPatch ii).2
      have h₀ : (0 : ℝ) ∉ (arc ii).data.patch := fun h => (lt_irrefl 0) (hpSub h).1
      have h₁ : (1 : ℝ) ∉ (arc ii).data.patch := fun h => (lt_irrefl 1) (hpSub h).2
      refine ⟨(hUnchanged hi h₀).self_of_nhds.trans (h.2.2.2.1 i).1,
        (hUnchanged hi h₁).self_of_nhds.trans (h.2.2.2.1 i).2.1,?_,?_,?_,?_⟩
      · rw [hdHit hi]
        exact (arc ii).smooth
      · rw [hdHit hi]
        simpa only [(arc ii).domain_eq] using (arc ii).injective
      · rw [hdHit hi]
        simpa only [(arc ii).domain_eq] using (arc ii).regular
      · intro t ht v
        by_cases htPatch : t ∈ (arc ii).data.patch
        · intro he
          have hBall := (arc ii).data.near_patch htPatch
          rw [← hdHit hi, he] at hBall
          exact (Set.disjoint_left.mp hDisjoint hBall) (Or.inl (Set.mem_range_self v))
        · rw [(hUnchanged hi htPatch).self_of_nhds]
          exact (h.2.2.2.1 i).2.2.2.2.2 t ht v
    · rw [hdMiss hi]
      exact h.2.2.2.1 i
  · intro i j hij
    by_cases hBoth : hit i ∧ hit j
    · obtain ⟨hi,hj⟩ := hBoth
      rw [hdHit hi,hdHit hj]
      have hIJ : (⟨i,hi⟩ : I) ≠ ⟨j,hj⟩ := fun h => hij (congrArg Subtype.val h)
      exact ⟨hPair _ _ hIJ, hTan _ _ hIJ⟩
    · obtain ⟨w,hw,hUnique⟩ := (h.2.2.2.2 i j hij).1
      refine ⟨⟨w,⟨hw.1,hw.2.1,(hGermPair hBoth hw.1 hw.2.1).1.mpr hw.2.2⟩,?_⟩,?_⟩
      · intro v hv
        exact hUnique v ⟨hv.1,hv.2.1,(hGermPair hBoth hv.1 hv.2.1).1.mp hv.2.2⟩
      · intro t ht u hu he
        obtain ⟨hI,hJ⟩ := (hGermPair hBoth ht hu).2 he
        rw [hI.deriv_eq,hJ.deriv_eq]
        exact (h.2.2.2.2 i j hij).2 t ht u hu ((hGermPair hBoth ht hu).1.mp he)
  · rintro w ⟨i,j,k,hij,hik,hjk,t,ht,u,hu,v,hv,hi,hj,hk⟩
    have hSome : ¬(hit i ∧ hit j ∧ hit k) := by
      rintro ⟨hiI,hjI,hkI⟩
      have hIIJ : (⟨i,hiI⟩ : I) ≠ ⟨j,hjI⟩ := fun h => hij (congrArg Subtype.val h)
      have hIIK : (⟨i,hiI⟩ : I) ≠ ⟨k,hkI⟩ := fun h => hik (congrArg Subtype.val h)
      have hJIK : (⟨j,hjI⟩ : I) ≠ ⟨k,hkI⟩ := fun h => hjk (congrArg Subtype.val h)
      rw [hdHit hiI] at hi
      rw [hdHit hjI] at hj
      rw [hdHit hkI] at hk
      exact hTriple _ _ _ hIIJ hIIK hJIK t ht u hu v hv ⟨hi.trans hj.symm,hi.trans hk.symm⟩
    have hWith {q : Fin m} {τ : ℝ} (hq : ¬hit q) (hτ : τ ∈ Icc (0 : ℝ) 1)
        (hw : d q τ = w) : tripleAt c w ∧ w ≠ z := by
      have hW : c q τ = w := by rwa [hdMiss hq] at hw
      refine ⟨⟨i,j,k,hij,hik,hjk,t,ht,u,hu,v,hv,?_,?_,?_⟩,?_⟩
      · exact ((hOutsidePair (i := i) (t := t) hq hτ).1.mp (hi.trans hw.symm)).trans hW
      · exact ((hOutsidePair (i := j) (t := u) hq hτ).1.mp (hj.trans hw.symm)).trans hW
      · exact ((hOutsidePair (i := k) (t := v) hq hτ).1.mp (hk.trans hw.symm)).trans hW
      · intro he
        exact hq ⟨τ,hτ,hW.trans he⟩
    by_cases hiI : hit i
    · by_cases hjI : hit j
      · exact hWith (fun hkI => hSome ⟨hiI,hjI,hkI⟩) hv hk
      · exact hWith hjI hu hj
    · exact hWith hiI ht hi

end ResolveFrozenCluster

#print axioms ResolveFrozenCluster.resolve_at
