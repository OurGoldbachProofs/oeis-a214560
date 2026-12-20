import Conjectures.Oeis.A214560GoalMain

-- Restate the target independently of the frozen statement's local definitions.
example : ∀ x : ℕ, ∃ i : ℕ, ∀ n > i,
    x < (if n = 0 then 1 else (Nat.digits 2 (n ^ 2)).count 0) :=
  Conjectures.Oeis.A214560GoalMain

#check Conjectures.Oeis.A214560GoalMain
#print axioms Conjectures.Oeis.A214560GoalMain
#check ZeroDigits.makeEuler
#print axioms ZeroDigits.makeEuler
#check ZeroDigits.noDescent
#print axioms ZeroDigits.noDescent
#check ZeroDigits.forceDescent
#print axioms ZeroDigits.forceDescent
#check Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian
#print axioms Conjectures.EmberEdisonNumberTheory.OaiVojtaArithmeticLimitJacobian
