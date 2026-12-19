module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Normalization
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward

/-! One local stress insertion in the normalized critical Ising field.
The lattice template, the mixed Ward response and the separated kernels
all refer to the same calibration. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open Filter MeasureTheory QFTInfra.Foundation
open scoped BigOperators Topology

/-- Realization of the Ward-normalized conformal stress by the fixed
radius-one template. C is its two-point coefficient in these units. -/
structure IsStressEnergyTensor (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (Δ : ℝ) (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ) : Prop where
  centered : IsCenteredTemplate ν ℓ
  smearedLimit : HasSmearedLimit ν z ℓ T
  ward : HasWardIdentity μ Δ T
  trace : IsTracelessWithContacts T
  separatedLimit : HasSeparatedLimit ν z ℓ T.kernel
  magnetic : RepresentsSeparatedMoments μ (magneticKernel T.kernel)
  agreement : AgreesAtSeparation T
  smooth : IsSmoothOffDiagonal T.kernel
  symmetricTraceless : IsSymmetricTraceless T.kernel
  conserved : IsConserved T.kernel
  primary : IsPrimary Δ T.kernel
  reflectionPositive : IsJointlyReflectionPositive T.kernel
  stressTwoPoint : HasStressTwoPoint ν z ℓ C T.kernel
  magneticThreePoint : HasMagneticThreePoint Δ T.kernel

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
end
