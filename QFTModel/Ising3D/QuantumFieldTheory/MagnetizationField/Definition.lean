module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition.NonGaussianField

/-! Scaling limits with Wightman reconstruction in arbitrary positive units.
The sequence, field unit, limiting law and reconstruction are parameters so
the same witnesses can be retained when the variance test changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField

open Filter MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- A centered nonzero limit in law and in every mixed moment along the
given sequence. W reconstructs the Schwinger distributions of this law. -/
def IsScalingLimit (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (W : WightmanFamily 2) : Prop :=
  IsVanishingMesh a ∧ IsFieldLimit ν atTop a z μ ∧ IsNonzeroLaw μ ∧
    (∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0) ∧
    IsWightmanReconstruction μ W

/-- The same law and reconstruction have a non-Gaussian marginal, strictly
negative Euclidean fourth cumulants on nonzero nonnegative tests and a
nonzero truncated Wightman four-point distribution. -/
def IsNonGaussianScalingLimit (ν : CriticalState) (a : ℕ → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) (W : WightmanFamily 2) : Prop :=
  IsVanishingMesh a ∧ IsFieldLimit ν atTop a z μ ∧ IsNonGaussianQuantumField μ W

/-- Standard deviation of the centered limiting magnetization tested at p. -/
def standardDeviation (μ : FieldLaw) (p : NormalizationTest) : ℝ :=
  Real.sqrt (∫ ω : TemperedField, (ω p.test) ^ 2 ∂μ.toMeasure)

end QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField
end
