module

public import QFTModel.Ising3D.StatisticalMechanics.Definition

/-! Finite sums of the critical spin correlation over the cube of radius r. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.StatisticalMechanics

/-- The box susceptibility χᵣ. -/
def boxSusceptibility (ν : CriticalState) (r : ℕ) : ℝ :=
  ∑ x ∈ box r, spinTwoPoint ν 0 x

/-- The truncated bubble diagram Bᵣ. -/
def bubbleDiagram (ν : CriticalState) (r : ℕ) : ℝ :=
  ∑ x ∈ box r, spinTwoPoint ν 0 x ^ 2

end QFTModel.Ising3D.StatisticalMechanics
end
