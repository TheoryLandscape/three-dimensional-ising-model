module

public import QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped BigOperators Topology

/-! ## Unique conformal field theory -/

/-- The full critical magnetization limit is a non-Gaussian CFT in unit
two-point normalization. Every nonzero weak subsequential limit in arbitrary
positive units gives this same theory up to a unique positive field multiplier. -/
theorem exists_unique_cft_limit (ν : CriticalState) :
    ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ),
      IsFieldLimit ν (𝓝[>] 0) id z μ ∧ IsNonGaussianQuantumField μ R ∧
      IsNormalizedConformalField μ Δ ∧ ClassifiesNonzeroLimits ν z μ R Δ := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
