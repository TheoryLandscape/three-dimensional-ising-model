module

public import QFTInfra.Foundation.TestFunction

/-!
# Linear growth of Wightman distributions

The additional bound R0′ in [OS II](https://doi.org/10.1007/BF01608978), equation (4.3),
uses the same coordinate seminorm as the Euclidean estimate.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.WightmanAxiom

open QFTInfra.Foundation

/-- R0′ of OS II (4.3). One positive integer slope and two positive
constants work simultaneously for all positive orders on the full test space. -/
def LinearGrowth {d : ℕ} (W : NPointFamily d) : Prop :=
  ∃ (w : ℕ) (A B : ℝ), 0 < w ∧ 0 < A ∧ 0 < B ∧
    ∀ n : ℕ, 0 < n → ∀ f : Test d n,
      ‖W n f‖ ≤ A * B ^ (n ^ 2) * growthSeminorm (n * w) f

end QFTInfra.WightmanAxiom
end
