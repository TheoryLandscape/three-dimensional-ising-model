module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField.Definition

/-! Exclusion of local higher-spin primary currents in the magnetic theory. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField

open QFTInfra.Foundation QFTInfra.WightmanAxiom

/-- The magnetic theory with its normalized stress has no nonzero
local symmetric traceless primary tensor of integer spin at least
three and dimension one above the spin. -/
theorem exists_no_higher_spin_currents (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ NoHigherSpin J Δ := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
