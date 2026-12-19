module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition.NonGaussianField

/-! The input is the predicate on one witness of the unique conformal
limit. The normalization and classification clauses are expanded from
ScaleAndConformalCovariance.Definition to keep the two problems independent. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped BigOperators Topology

/-- The four conjuncts under the existentials of exists_unique_cft_limit.
They use the same multiplier, law, reconstruction and dimension. -/
def IsMagneticCFTLimit (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) : Prop :=
  IsFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNonGaussianQuantumField μ R ∧
  (IsScaleCovariant μ Δ ∧
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K ∧
      IsConformallyCovariant Δ K ∧
      ∀ x y : Point 2, x ≠ y → K 2 ![x, y] = radius (x - y) ^ (-2 * Δ)) ∧
  ∀ (a : ℕ → ℝ) (w : ℝ → NormalizationFactor) (η : FieldLaw),
    IsVanishingMesh a → IsWeakFieldLimit ν atTop a w η → IsNonzeroLaw η →
    ∃ c : NormalizationFactor,
      Tendsto (fun j => (w (a j) : ℝ) / (z (a j) : ℝ)) atTop (𝓝 (c : ℝ)) ∧
      (∀ b : NormalizationFactor, η = μ.map (fun ω => (b : ℝ) • ω) ↔ b = c) ∧
      (∀ δ : ℝ, IsScaleCovariant η δ ↔ δ = Δ) ∧
      (∃ T : WightmanFamily 2, IsWightmanReconstruction η T) ∧
      ∀ T : WightmanFamily 2, IsWightmanReconstruction η T →
        ∀ n f, T.W n f = ((c : ℝ) : ℂ) ^ n * R.W n f

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
end
