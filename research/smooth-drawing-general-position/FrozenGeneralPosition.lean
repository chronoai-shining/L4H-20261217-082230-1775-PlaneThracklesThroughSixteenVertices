import ResolveFrozenCluster
import Mathlib.Data.Set.Card

open Set

namespace FrozenGeneralPosition

variable {n m : ℕ} {p : Fin n → P30} {a b : Fin m → Fin n}
variable {c : Fin m → ℝ → P30}

def badPoints (p : Fin n → P30) (c : Fin m → ℝ → P30) : Set P30 :=
  {z | ResolveFrozenCluster.tripleAt c z ∧ ∀ v, z ≠ p v}

theorem badPoints_finite (h : drawing30 p a b c) : (badPoints p c).Finite := by
  classical
  let wherePair (pair : Fin m × Fin m) :=
    if hne : pair.1 ≠ pair.2 then
      c pair.1 (SmoothCrossingData.parameters h pair.1 pair.2 hne).1
    else c pair.1 0
  apply (Set.finite_range wherePair).subset
  intro z hz
  obtain ⟨i,j,k,hij,_,_,t,ht,u,hu,v,hv,hi,hj,hk⟩ := hz.1
  have hf := SmoothCrossingData.crossing_unique h i j hij (t,u)
    ⟨ht,hu,hi.trans hj.symm⟩
  refine ⟨(i,j),?_⟩
  have htEq : t = (SmoothCrossingData.parameters h i j hij).1 := congrArg Prod.fst hf
  simpa [wherePair,hij,← htEq] using hi

theorem exists_without_interior_triples (h : drawing30 p a b c) :
    ∃ d : Fin m → ℝ → P30, drawing30 p a b d ∧
      SmoothCrossingData.noTripleInteriorCrossings d := by
  classical
  suffices solve : ∀ k : ℕ, ∀ c : Fin m → ℝ → P30, drawing30 p a b c →
      (badPoints p c).ncard = k →
      ∃ d : Fin m → ℝ → P30, drawing30 p a b d ∧
        SmoothCrossingData.noTripleInteriorCrossings d by
    exact solve _ c h rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro c hc hk
    by_cases hBad : (badPoints p c).Nonempty
    · obtain ⟨z,hz⟩ := hBad
      obtain ⟨d,hd,hResolve⟩ := ResolveFrozenCluster.resolve_at hc hz.2
      have hSub : badPoints p d ⊂ badPoints p c := by
        refine ⟨fun w hw => ⟨(hResolve w hw.1).1,hw.2⟩,?_⟩
        exact fun hBack => (hResolve z (hBack hz).1).2 rfl
      have hLess := Set.ncard_lt_ncard hSub (badPoints_finite hc)
      exact ih _ (hLess.trans_eq hk) d hd rfl
    · refine ⟨c,hc,?_⟩
      intro i j k hij hik hjk t ht u hu v hv hJ hK
      apply hBad
      refine ⟨c i t,⟨i,j,k,hij,hik,hjk,t,Ioo_subset_Icc_self ht,
        u,Ioo_subset_Icc_self hu,v,Ioo_subset_Icc_self hv,rfl,hJ.symm,hK.symm⟩,?_⟩
      exact (hc.2.2.2.1 i).2.2.2.2.2 t ht

end FrozenGeneralPosition

#print axioms FrozenGeneralPosition.badPoints_finite
#print axioms FrozenGeneralPosition.exists_without_interior_triples
