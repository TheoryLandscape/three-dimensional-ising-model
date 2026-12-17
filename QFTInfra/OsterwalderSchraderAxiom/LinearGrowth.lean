module

public import QFTInfra.OsterwalderSchraderAxiom.ScalarField

/-!
# Linear growth of Schwinger distributions

Osterwalder and Schrader, *Axioms for Euclidean Green's Functions II*, equations
(2.1) and (4.1), bound the joint-test seminorm at a derivative order linear in
the number of insertions. Both forms use the joint test space.
The growth estimates quantify over one set of constants for all orders.
-/

@[expose] public section

namespace QFTInfra.OsterwalderSchraderAxiom

open QFTInfra.Foundation (schwartzBound growthSeminorm)
noncomputable section

/-- The positive-arity estimate in OS II (4.1). One derivative-order rate and
one factorial bound work for all arities and all joint tests flat at coincidences.
`NormalizedSchwinger` supplies the separate zero-point condition. -/
def LinearGrowth {d : ℕ} (S : SchwingerFamily d) : Prop :=
  ∃ (s : ℕ) (A γ : ℝ), 0 < s ∧ 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ f : ZeroTest d n,
    ‖S n f‖ ≤ A * (n.factorial : ℝ) ^ γ * growthSeminorm (n * s) f.val

/-- E0′ of OS II (4.1). The common coordinate estimate uses a positive
integer slope, a factorial coefficient and all strictly positive arities. -/
def OriginalGrowth {d : ℕ} (S : SchwingerFamily d) : Prop :=
  NormalizedSchwinger S ∧ LinearGrowth S

/-- Equivalent formulation of E0′ used by the qualitative theorem.
It permits slope zero and an exponential factor and includes arity zero. -/
def ArityLinearGrowth {d : ℕ} (S : SchwingerFamily d) : Prop :=
  NormalizedSchwinger S ∧
    ∃ (s : ℕ) (A B γ : ℝ), 0 < A ∧ 0 < B ∧ ∀ (n : ℕ) (f : ZeroTest d n),
      ‖S n f‖ ≤ A * B ^ n * (n.factorial : ℝ) ^ γ * schwartzBound (n * s) f.val

end
end QFTInfra.OsterwalderSchraderAxiom
