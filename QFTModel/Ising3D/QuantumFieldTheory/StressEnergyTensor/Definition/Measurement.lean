module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Lattice

/-! Two-spin and four-spin measurements on the unit lattice in formula (C).
The coordinate labels 0, 1 and 2 correspond to the axes e₁, e₂ and e₃.
All expectations are ordinary products under the same critical free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open MeasureTheory

/-- J = P₁ − P₂ uses the same two symmetrized bonds as the diagonal stress. -/
def bondDifference (σ : SpinConfiguration) (x : Site) : ℝ :=
  bond σ x 0 - bond σ x 1

/-- qₙ is the spin two-point function at displacement n e₁. -/
def axialSpinCorrelation (ν : CriticalState) (n : ℕ) : ℝ :=
  ∫ σ, spinValue σ 0 * spinValue σ (Pi.single 0 (n : ℤ)) ∂ν.val.toMeasure

/-- Aₙ pairs the two bond differences at separation n e₃. -/
def shearCorrelation (ν : CriticalState) (n : ℕ) : ℝ :=
  ∫ σ, bondDifference σ 0 * bondDifference σ (Pi.single 2 (n : ℤ)) ∂ν.val.toMeasure

/-- Mₙ pairs a bond difference with two spins at opposite sites ±n e₁. -/
def shearSpinCorrelation (ν : CriticalState) (n : ℕ) : ℝ :=
  let x : Site := Pi.single 0 (n : ℤ)
  ∫ σ, bondDifference σ 0 * spinValue σ x * spinValue σ (-x) ∂ν.val.toMeasure

/-- The finite-distance magnetic dimension Δₙ from the ratio at n and 2n. -/
def latticeDimension (ν : CriticalState) (n : ℕ) : ℝ :=
  Real.log (axialSpinCorrelation ν n / axialSpinCorrelation ν (2 * n)) / (2 * Real.log 2)

/-- The sequence in (C), including its numerical prefactor. It uses only
the spin law and the integer distance. Its limit is in Ward units. -/
def latticeStressCoefficient (ν : CriticalState) (n : ℕ) : ℝ :=
  let q := axialSpinCorrelation ν
  9 / (8 * Real.pi ^ 2 * (Real.log 2) ^ 2) * (Real.log (q n / q (2 * n))) ^ 2 *
    (q (2 * n) ^ 2 * shearCorrelation ν n / shearSpinCorrelation ν n ^ 2)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
end
