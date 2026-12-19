module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward.Definition

/-! Conformal Ward identities for arbitrary local fields in the Ising theory. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward

open QFTInfra.Foundation QFTInfra.WightmanAxiom

/-- The normalized stress implements the geometric conformal action on
arbitrary local insertions. Its negative outward flux gives the sum of
the independently defined slot responses at the enclosed points. -/
theorem exists_local_conformal_ward (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H),
      Realizes R Δ T.kernel J W M ∧ ActsOnLocalFields J M Δ := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
