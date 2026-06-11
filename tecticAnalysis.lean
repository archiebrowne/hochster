import Mathlib.Tactic.TacticAnalysis
import Mathlib.Tactic.TacticAnalysis.Declarations
import Mathlib
theorem absoluteValue_trivial_of_finite {k : Type*} [Field k] [Finite k]
    (v : AbsoluteValue k ℝ) (x : k) (hx : x ≠ 0) : v x = 1 := sorry
theorem isNonarchimedean_of_charP {k : Type*} [Field k] {p : ℕ} [Fact (Nat.Prime p)]
    [CharP k p] (v : AbsoluteValue k ℝ) : IsNonarchimedean (fun x => v x) := sorry

theorem positive_char_nonarch :
    (∀ (k : Type) [Field k] (p : ℕ) [Fact (Nat.Prime p)] [CharP k p]
        (v : AbsoluteValue k ℝ), IsNonarchimedean (fun x => v x)) ∧
      (∀ (k : Type) [Field k] [Fintype k] (v : AbsoluteValue k ℝ) (x : k),
        x ≠ 0 → v x = 1) := by
                              refine ⟨?_, ?_⟩
                              ·
                                intro _ _ _ _ _ v
                                -- haveI := hp
                                -- haveI := hcp
                                exact isNonarchimedean_of_charP v
                              · intro _ _ _ v x hx
                                --haveI : Finite k := Finite.of_fintype k
                                exact absoluteValue_trivial_of_finite v x hx

register_option linter.tacticAnalysis.terminalMembershipSimp : Bool := {
  defValue := false
  descr := "Replace terminal steps in a proof with a set membership restricted simp set."
}

open Mathlib.TacticAnalysis

-- would prefer the linter to report the speedup in heartbreats
--set_option linter.tacticAnalysis.verifyGrindOnly true
set_option linter.tacticAnalysis.rwMerge true
set_option linter.unusedSimpArgs true
-- set_option linter.tacticAnalysis.mergeWithGrind true -- this seems worse than terminalToGrind
set_option linter.tacticAnalysis.terminalToGrind true
-- set_option linter.tacticAnalysis.tryAtEachStep.showTiming true
-- set_option linter.tacticAnalysis.tryAtEachStepGrind true
set_option linter.tacticAnalysis.introMerge true
theorem mine : ∀ a b c : Nat, a + (b + c) + a = 2 * a + c + b := by
  intro a b c
  simp [Nat.add_comm, ← Nat.add_assoc a a (b + c), Eq.symm (Nat.two_mul a)]
  exact Nat.add_assoc b c (2 * a)


def tryAteachStepMembershipSimp := tryAtEachStep

@[tacticAnalysis linter.tacticAnalysis.terminalMembershipSimp]
def terminalMembershipSimp : Config where
  run seq := sorry







register_option linter.tacticAnalysis.terminalGrindOnly : Bool := {
  defValue := false
  descr := "Replace terminal steps in a proof with a set membership restricted simp set."
}
