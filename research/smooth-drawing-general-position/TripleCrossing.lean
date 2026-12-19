import Target
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

namespace TripleCrossing

def points : Fin 6 → ℝ × ℝ :=
  ![(-1, 0), (1, 0), (0, -1), (0, 1), (-1, -1), (1, 1)]

def tail : Fin 3 → Fin 6 := ![0, 2, 4]

def head : Fin 3 → Fin 6 := ![1, 3, 5]

def directions : Fin 3 → ℝ × ℝ := ![(1, 0), (0, 1), (1, 1)]

def curves (i : Fin 3) (t : ℝ) : ℝ × ℝ := (2 * t - 1) • directions i

private theorem directions_nonzero (i : Fin 3) : directions i ≠ 0 := by
  fin_cases i <;> norm_num [directions, Prod.ext_iff]

private theorem coordinate_smul_inj (i : Fin 3) {x y : ℝ}
    (h : x • directions i = y • directions i) : x = y := by
  fin_cases i
  · simpa [directions] using congrArg Prod.fst h
  · simpa [directions] using congrArg Prod.snd h
  · simpa [directions] using congrArg Prod.fst h

private theorem distinct_directions (i j : Fin 3) (hij : i ≠ j) {x y : ℝ}
    (h : x • directions i = y • directions j) : x = 0 ∧ y = 0 := by
  have hFst := congrArg Prod.fst h
  have hSnd := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;>
    norm_num [directions] at * <;>
    constructor <;> linarith

theorem curve_derivative (i : Fin 3) (t : ℝ) : deriv (curves i) t = (2 : ℝ) • directions i := by
  have h : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
  exact (h.smul_const (directions i)).deriv

theorem crossing_time (i j : Fin 3) (hij : i ≠ j) (t u : ℝ) :
    curves i t = curves j u ↔ t = 1 / 2 ∧ u = 1 / 2 := by
  constructor
  · intro h
    have hc := distinct_directions i j hij h
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  · rintro ⟨rfl, rfl⟩
    norm_num [curves]

theorem is_drawing : drawing30 points tail head curves := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    have hFst := congrArg Prod.fst h
    have hSnd := congrArg Prod.snd h
    fin_cases i <;> fin_cases j <;> norm_num [points] at *
  · intro i
    fin_cases i <;> decide
  · intro i j h
    have he := congrArg Prod.fst h
    fin_cases i <;> fin_cases j <;> norm_num [tail] at *
  · intro i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> norm_num [curves, directions, points, tail, Prod.ext_iff]
    · fin_cases i <;> norm_num [curves, directions, points, head, Prod.ext_iff]
    · unfold curves
      apply ContDiff.smul_const
      fun_prop
    · intro x _ y _ hxy
      have h := coordinate_smul_inj i hxy
      linarith
    · intro x _
      rw [curve_derivative]
      exact smul_ne_zero (by norm_num) (directions_nonzero i)
    · intro x hx v h
      have hFst := congrArg Prod.fst h
      have hSnd := congrArg Prod.snd h
      fin_cases i <;> fin_cases v <;> norm_num [curves, points, directions] at * <;>
        linarith [hx.1, hx.2]
  · intro i j hij
    constructor
    · refine ⟨(1/2, 1/2), ⟨by norm_num, by norm_num, (crossing_time i j hij _ _).mpr ⟨rfl,rfl⟩⟩, ?_⟩
      rintro ⟨t,u⟩ ⟨_,_,h⟩
      exact Prod.ext ((crossing_time i j hij _ _).mp h).1 ((crossing_time i j hij _ _).mp h).2
    · intro t _ u _ _ r h
      rw [curve_derivative, curve_derivative, smul_smul] at h
      have he := (distinct_directions i j hij h).1
      norm_num at he

theorem coincident_crossings :
    curves 0 (1 / 2) = curves 1 (1 / 2) ∧ curves 0 (1 / 2) = curves 2 (1 / 2) := by
  norm_num [curves]

end TripleCrossing

#print axioms TripleCrossing.is_drawing
#print axioms TripleCrossing.coincident_crossings
