module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-! The response to a compact magnetic displacement on quadratic tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability

open QFTInfra.Foundation

/-- Vary one magnetic test at a time using the traceless contact
convention, including the dimension term for a compressible velocity. -/
def response (μ : FieldLaw) (Δ : ℝ) (v : Fin 3 → RealTest) (f g : RealTest) : ℝ :=
  mixedMoment μ ![wardTest Δ v f, g] + mixedMoment μ ![f, wardTest Δ v g]

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability
end
