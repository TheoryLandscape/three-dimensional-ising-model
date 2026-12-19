module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition

/-! The restriction of a magnetic observation to a local test region. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation

open QFTInfra.Foundation

/-- Compactly supported real smooth tests contained in the region U. -/
abbrev Test (U : Set (Point 2)) : Type :=
  {f : RealTest // HasCompactSupport (f : Point 2 → ℝ) ∧ tsupport (f : Point 2 → ℝ) ⊆ U}

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation
