module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Definition

/-! The Ising stress triple in real-scalar and Majorana units. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- One pair of real coefficients gives every separated three-stress
correlation. The Ward sum is fixed by the two-point coefficient of
the same realization. -/
theorem stress_wick_decomposition (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    ∃! d : ℝ × ℝ, d.1 + d.2 = 32 * Real.pi ^ 2 * C / 3 ∧
      ∀ x y w : Point 2, x ≠ y → x ≠ w → y ≠ w → ∀ A B D : Tensor,
        ofMixed T.kernel ![x, y, w] ![A, B, D] =
          d.1 * scalarTriple x y w A B D + d.2 * majoranaTriple x y w A B D := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ThreePoint.Wick.Decomposition
