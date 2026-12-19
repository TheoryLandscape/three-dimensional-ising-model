module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Measurement

/-! The conformal stress tensor of the critical three-dimensional Ising model. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open QFTInfra.WightmanAxiom (WightmanFamily)
open Filter
open scoped Topology

/-! ## Lattice realization -/

/-- For every witness of the normalized magnetic CFT limit, exactly one
positive calibration of the fixed lattice tensor realizes a single conformal
stress with the all-orders Ward identity and the separated mixed moments.
Uniqueness concerns the two constants in this template. -/
theorem exists_stress_energy_tensor (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C := by
  sorry

/-! ## Two-point coefficient -/

/-- Formula (C) recovers the two-point coefficient of every stress
realization above from the original two-spin and four-spin expectations.
The logarithm and the quotient are defined at every sufficiently large
distance. The same two-spin ratio recovers the magnetic dimension. -/
theorem tendsto_lattice_stress_coefficient (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    (∀ᶠ n in atTop, 0 < axialSpinCorrelation ν n ∧ 0 < axialSpinCorrelation ν (2 * n) ∧
      0 < shearCorrelation ν n ∧ shearSpinCorrelation ν n ≠ 0) ∧
    Tendsto (latticeDimension ν) atTop (𝓝 Δ) ∧
    Tendsto (latticeStressCoefficient ν) atTop (𝓝 C) := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
