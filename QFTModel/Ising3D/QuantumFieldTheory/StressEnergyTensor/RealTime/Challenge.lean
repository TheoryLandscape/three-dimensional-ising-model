module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Joint

/-! The local stress tensor of the three-dimensional critical Ising theory. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

open QFTInfra.Foundation QFTInfra.WightmanAxiom

/-- Fix any normalized magnetic limit. One Hilbert space, joint field,
distribution, magnetic net and Euclidean continuation work simultaneously
for every positively calibrated lattice stress. Such a stress exists. -/
theorem exists_joint_stress_tensor (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (J : JointField 2 H Label) (W : JointDistribution 2 Label)
      (M : Set (Point 2) → VonNeumannAlgebra H) (K : SeparatedKernel Label),
      (∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
        ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C) ∧
      ∀ (ℓ : ℝ × ℝ) (T : StressInsertion) (C : ℝ), 0 < ℓ.1 → 0 < ℓ.2 → 0 < C →
        IsStressEnergyTensor ν z μ Δ ℓ T C → IsJointStressTheory R Δ T C J W M K := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
