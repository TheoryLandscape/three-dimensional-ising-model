module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation.Definition

/-! Generation of the even sector by the Ising stress tensor. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation

open QFTInfra.Foundation QFTInfra.WightmanAxiom

/-- The stress generates all spin-flip even vectors globally.
Inside any wedge or double cone it generates precisely the bounded
even operators of the magnetic algebra of that same region. -/
theorem exists_even_stress_generation (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧
        ∃ Γ : H ≃ₗᵢ[ℂ] H, GeneratesEvenTheory J Γ M := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
