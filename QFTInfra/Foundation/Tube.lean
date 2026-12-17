module

public import QFTInfra.Foundation.Minkowski

/-!
# Tubes in complex spacetime

The convention here includes the displacement of the first imaginary
point from the origin. The remaining displacements are consecutive
differences. We also use the union over permutations and proper complex
Lorentz transformations.
[Forward tube](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L70-L84)
and [extended tube](https://github.com/xiyin137/OSreconstruction/blob/cf0904e34a7c146a9f312f601e3707dca4a87697/os-reconstruction/verification/comparator/Definitions.lean#L417-L440).
-/

/-
Adapted from OSReconstruction, verification/comparator/Definitions.lean,
revision cf0904e34a7c146a9f312f601e3707dca4a87697.
Copyright (c) 2025 ModularPhysics Contributors. All rights reserved.
Released under Apache 2.0 license. Both tubes use the shared metric.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Foundation.Tube

open QFTInfra.Foundation.Minkowski

/-- Ordered imaginary displacements. The first increment starts at the origin
and each subsequent increment starts at the preceding insertion. -/
def ForwardDirection {d n : ℕ} (y : Config d n) : Prop :=
  ∀ k : Fin n,
    let prev : Point d := if k.val = 0 then 0 else
      y ⟨k.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le k.val 1) k.isLt⟩
    y k - prev ∈ openFutureCone d

/-- Absolute-coordinate forward tube. The condition on the first imaginary
point makes this smaller than the difference-only tube when n is positive. -/
def forwardTube (d n : ℕ) : Set (ComplexConfig d n) :=
  {z | ForwardDirection (d := d) (n := n) (fun i μ => (z i μ).im)}

/-- Apply one proper complex Lorentz matrix to the configuration, allowing
any ordering of the labels in the starting tube. -/
def permutedExtendedTube (d n : ℕ) : Set (ComplexConfig d n) :=
  {z | ∃ (π : Equiv.Perm (Fin n)) (L : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ)
      (w : ComplexConfig d n), IsProperLorentz L ∧ w ∘ π ∈ forwardTube d n ∧
        z = fun i => L.mulVec (w i)}

end QFTInfra.Foundation.Tube
end
