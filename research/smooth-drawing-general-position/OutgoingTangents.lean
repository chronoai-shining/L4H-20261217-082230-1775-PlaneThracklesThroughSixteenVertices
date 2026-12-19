import Target
import SmoothCrossingData
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort

namespace OutgoingTangents

open SmoothCrossingData

variable {n m : ℕ} {points : Fin n → P30} {tail head : Fin m → Fin n}
variable {curves : Fin m → ℝ → P30}

def incident (tail head : Fin m → Fin n) (v : Fin n) (e : Fin m) : Prop :=
  tail e = v ∨ head e = v

noncomputable def endpointTime (tail : Fin m → Fin n) (v : Fin n) (e : Fin m) : ℝ :=
  if tail e = v then 0 else 1

noncomputable def outgoing (tail : Fin m → Fin n) (curves : Fin m → ℝ → P30)
    (v : Fin n) (e : Fin m) : P30 :=
  (if tail e = v then (1 : ℝ) else -1) • deriv (curves e) (endpointTime tail v e)

theorem endpointTime_mem (v : Fin n) (e : Fin m) :
    endpointTime tail v e ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases ht : tail e = v <;> simp [endpointTime, ht]

theorem curve_endpoint (h : drawing30 points tail head curves) {v : Fin n} {e : Fin m}
    (he : incident tail head v e) : curves e (endpointTime tail v e) = points v := by
  by_cases ht : tail e = v
  · simpa [endpointTime, ht] using (h.2.2.2.1 e).1
  · have hh : head e = v := he.resolve_left ht
    simpa [endpointTime, ht, hh] using (h.2.2.2.1 e).2.1

theorem det_smul (a b : ℝ) (u w : P30) :
    determinant (a • u) (b • w) = a * b * determinant u w := by
  change (a * u.1) * (b * w.2) - (a * u.2) * (b * w.1) =
    a * b * (u.1 * w.2 - u.2 * w.1)
  ring

theorem outgoing_det_ne_zero (h : drawing30 points tail head curves) {v : Fin n} {e f : Fin m}
    (he : incident tail head v e) (hf : incident tail head v f) (hef : e ≠ f) :
    determinant (outgoing tail curves v e) (outgoing tail curves v f) ≠ 0 := by
  have ht := endpointTime_mem (tail := tail) v e
  have hu := endpointTime_mem (tail := tail) v f
  have hcross := (curve_endpoint h he).trans (curve_endpoint h hf).symm
  have hdet := determinant_ne_zero
    ((h.2.2.2.1 f).2.2.2.2.1 _ hu)
    ((h.2.2.2.2 e f hef).2 _ ht _ hu hcross)
  unfold outgoing
  rw [det_smul]
  have nonzeroSign (i : Fin m) : (if tail i = v then (1 : ℝ) else -1) ≠ 0 := by
    split <;> norm_num
  exact mul_ne_zero (mul_ne_zero (nonzeroSign e) (nonzeroSign f)) hdet

def asComplex (u : P30) : ℂ := ⟨u.1, u.2⟩

theorem det_eq_zero_of_arg_eq {u w : P30}
    (harg : (asComplex u).arg = (asComplex w).arg) :
    determinant u w = 0 := by
  have ux : ‖asComplex u‖ * Real.cos (asComplex u).arg = u.1 :=
    Complex.norm_mul_cos_arg (asComplex u)
  have uy : ‖asComplex u‖ * Real.sin (asComplex u).arg = u.2 :=
    Complex.norm_mul_sin_arg (asComplex u)
  have wx : ‖asComplex w‖ * Real.cos (asComplex u).arg = w.1 := by
    rw [harg]
    exact Complex.norm_mul_cos_arg (asComplex w)
  have wy : ‖asComplex w‖ * Real.sin (asComplex u).arg = w.2 := by
    rw [harg]
    exact Complex.norm_mul_sin_arg (asComplex w)
  unfold determinant
  rw [← ux, ← uy, ← wx, ← wy]
  ring

noncomputable def angle (tail : Fin m → Fin n) (curves : Fin m → ℝ → P30)
    (v : Fin n) (e : Fin m) : ℝ :=
  (asComplex (outgoing tail curves v e)).arg

theorem angle_injective (h : drawing30 points tail head curves) (v : Fin n) :
    Set.InjOn (angle tail curves v) {e | incident tail head v e} := by
  intro e he f hf hangle
  by_contra hef
  exact outgoing_det_ne_zero h he hf hef (det_eq_zero_of_arg_eq hangle)


/-- The incident edges admit a strictly ordered list of outward tangent arguments. -/
theorem exists_angle_order (h : drawing30 points tail head curves) (v : Fin n) :
    ∃ edges : List (Fin m), (∀ e, e ∈ edges ↔ incident tail head v e) ∧
      edges.Pairwise (fun e f => angle tail curves v e < angle tail curves v f) := by
  classical
  let Incident := {e : Fin m // incident tail head v e}
  let argument : Incident → ℝ := fun e => angle tail curves v e.val
  have hinj : Function.Injective argument := by
    intro e f hef
    exact Subtype.ext (angle_injective h v e.property f.property hef)
  let r : Incident → Incident → Prop := fun a b => argument a ≤ argument b
  let _ : DecidableRel r := Classical.decRel r
  let _ : IsTrans Incident r := ⟨fun _ _ _ hab hbc => le_trans hab hbc⟩
  let _ : Std.Antisymm r := ⟨fun a b hab hba => hinj (le_antisymm hab hba)⟩
  let _ : Std.Total r := ⟨fun a b => le_total (argument a) (argument b)⟩
  let all : Finset Incident := Finset.univ
  let ordered := all.sort r
  have hle : ordered.Pairwise r := Finset.pairwise_sort _ _
  have hne : ordered.Pairwise (· ≠ ·) := Finset.sort_nodup _ _
  have hlt : ordered.Pairwise (fun e f => argument e < argument f) :=
    hle.imp₂ (fun a b (hab : r a b) hn => by
      change argument a ≤ argument b at hab
      exact lt_of_le_of_ne hab (fun he => hn (hinj he))) hne
  refine ⟨ordered.map Subtype.val, ?_, List.pairwise_map.mpr hlt⟩
  intro e
  constructor
  · intro he
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp he
    exact x.property
  · intro he
    have hmem : (⟨e, he⟩ : Incident) ∈ ordered := by
      have h : (⟨e, he⟩ : Incident) ∈ ordered.toFinset := by
        change (⟨e, he⟩ : Incident) ∈ (all.sort r).toFinset
        rw [Finset.sort_toFinset]
        exact Finset.mem_univ _
      exact List.mem_toFinset.mp h
    exact List.mem_map.mpr ⟨⟨e, he⟩, hmem, rfl⟩

end OutgoingTangents

#print axioms OutgoingTangents.outgoing_det_ne_zero
#print axioms OutgoingTangents.angle_injective
#print axioms OutgoingTangents.exists_angle_order
