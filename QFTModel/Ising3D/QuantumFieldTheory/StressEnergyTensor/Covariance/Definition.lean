module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition

/-! Stress fluctuations on the original critical lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance

open MeasureTheory QFTInfra.Foundation

/-- The two contractions are centered by the lattice stress realization. -/
def latticeCovariance (ν : CriticalState) (ℓ : ℝ × ℝ) (A D : Tensor) (x : Site) : ℝ :=
  ∫ σ, contract A (latticeTensor ℓ σ 0) * contract D (latticeTensor ℓ σ x)
    ∂ν.val.toMeasure

/-- The stress has scaling dimension three, so its rescaling cancels the
cell volume. For a positive spacing and compact support the sum is finite. -/
def stressSum (ℓ : ℝ × ℝ) (H : Point 2 → Tensor) (a : ℝ) (σ : SpinConfiguration) : ℝ :=
  ∑' x : Site, contract (latticeTensor ℓ σ x) (H (latticePoint a x))

/-- A symmetric stress test sees a traceless component at some point. -/
def HasShear (H : Point 2 → Tensor) : Prop :=
  ∃ x, H x ≠ ((H x).trace / 3) • (1 : Tensor)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance
end
