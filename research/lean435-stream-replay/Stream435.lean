import ThrackleFormula.Theorem
import Std.Tactic.BVDecide.LRAT.Internal.Add
import Std.Tactic.BVDecide.LRAT.Internal.Delete
import Std.Tactic.BVDecide.LRAT.Internal.Empty
import Std.Tactic.BVDecide.LRAT.Internal.Rat

namespace Thrackle
namespace Stream

open Std.Sat Std.Tactic.BVDecide.LRAT
open Std.Tactic.BVDecide.LRAT.Internal (State)

structure ReplayState (goal : Prop) where
  state : State
  back : state.toCNF.Unsat → goal

def ReplayState.init (cnf : CNF Nat) : ReplayState cnf.Unsat :=
  ⟨State.ofCNF cnf, fun h => by simpa using h⟩

inductive Outcome (goal : Prop) where
  | next (state : ReplayState goal)
  | unsat (h : goal)
  | rejected

private def toClause (literals : Array Int) : CNF.Clause Nat :=
  .ofLiterals <| literals.toList.filterMap fun lit =>
    if lit > 0 then some (lit.natAbs - 1, true)
    else if lit < 0 then some (lit.natAbs - 1, false)
    else none

def ReplayState.step {goal : Prop} (s : ReplayState goal) (action : IntAction) :
    Outcome goal :=
  match action with
  | .addEmpty _ hints =>
    if h : s.state.checkEmpty hints = true then
      .unsat (s.back (CNF.unsat_of_entails_clause_unsat
        (h1 := by simp) (State.entails_clause_empty_of_checkEmpty h)))
    else .rejected
  | .addRup _ literals hints =>
    let clause := toClause literals
    if h : s.state.checkRup clause hints = true then
      .next ⟨s.state.add clause, fun hu => s.back
        (CNF.unsat_of_entails_unsat (h1 := hu)
          (State.entails_add_of_entails_clause (State.entails_clause_of_checkRup h)))⟩
    else .rejected
  | .addRat _ literals pivot hints additions =>
    let clause := toClause literals
    if h : s.state.checkRat clause ⟨pivot.1 - 1, pivot.2⟩ hints additions = true then
      .next ⟨s.state.add clause, fun hu => s.back
        (by
          apply CNF.unsat_of_forall_exists
          intro assignment hs
          apply State.unsat_of_unsat_of_checkRat h hs
          exact hu)⟩
    else .rejected
  | .del ids =>
    .next ⟨s.state.deleteMany ids,
      fun hu => s.back (CNF.unsat_of_entails_unsat (h1 := hu) State.entails_deleteMany)⟩

def accepts {goal : Prop} (s : ReplayState goal) : List IntAction → Bool
  | [] => false
  | a :: rest =>
    match s.step a with
    | .next s' => accepts s' rest
    | .unsat _ => true
    | .rejected => false

theorem accepts_sound {goal : Prop} (s : ReplayState goal) (proof : List IntAction) :
    accepts s proof = true → goal := by
  induction proof generalizing s with
  | nil => simp [accepts]
  | cons a rest ih =>
    intro h
    unfold accepts at h
    split at h
    · exact ih _ h
    · assumption
    · simp at h

end Stream

open Std.Tactic.BVDecide in
theorem no_pattern_of_stream435 (G : Inst) (proof : List LRAT.IntAction)
    (h : Stream.accepts (Stream.ReplayState.init (formulaOf G).toStd) proof = true)
    (P : Pattern G) : ¬ Satisfies P :=
  no_pattern_of_unsat G (Stream.accepts_sound _ proof h) P

end Thrackle

#print axioms Thrackle.no_pattern_of_stream435
