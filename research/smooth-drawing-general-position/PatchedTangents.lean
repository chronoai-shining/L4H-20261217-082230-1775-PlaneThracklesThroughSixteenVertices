import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

namespace PatchedTangents

/-- The inverse shear takes the graph tangent to this derivative of the
parametrized arc. -/
theorem hasDerivAt_graph_lift {X g : ℝ → ℝ} {t d slope p q s : ℝ}
    (hX : HasDerivAt X d t) (hg : HasDerivAt g slope (X t)) :
    HasDerivAt (fun z => (p + X z - s*g (X z), q + g (X z)))
      (d-s*(slope*d), slope*d) t := by
  have hG := hg.comp t hX
  have hS := HasDerivAt.const_mul s hG
  have hF : HasDerivAt (fun z => p + X z - s*g (X z)) (d-s*(slope*d)) t :=
    HasDerivAt.fun_sub (hX.const_add p) hS
  exact hF.prodMk (hG.const_add q)

/-- Distinct graph slopes give transverse lifted arc tangents, even if the
two arcs use different speeds or opposite orientations. -/
theorem transverse {s d e a b : ℝ} (hd : d ≠ 0) (hab : a ≠ b) :
    ∀ factor : ℝ,
      (d-s*(a*d),a*d) ≠ factor • (e-s*(b*e),b*e) := by
  intro factor h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change d-s*(a*d) = factor*(e-s*(b*e)) at h₁
  change a*d = factor*(b*e) at h₂
  have hFactors : d = factor*e := by nlinarith only [h₁,h₂,congrArg (s * ·) h₂]
  have hSame : a*d = b*d := by linear_combination h₂ - b*hFactors
  exact hab (mul_right_cancel₀ hd hSame)

end PatchedTangents

#print axioms PatchedTangents.hasDerivAt_graph_lift
#print axioms PatchedTangents.transverse
