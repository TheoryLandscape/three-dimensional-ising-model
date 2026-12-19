module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow.Definition

/-! Infinitesimal conformal charge on integrable magnetic observables. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)

/-- Each generator has a short flow and a bounded annular representative
acting on every separated pair of integrable observations. -/
theorem weak_conformal_ward (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (r : ℝ) (hr : 0 < r) :
    ConformalWard μ Δ T r := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Observable.Flow
