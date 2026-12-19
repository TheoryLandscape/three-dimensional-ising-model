module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition

/-! The displacement functional on bounded smooth cylinders is not
bounded by any constant times the supremum norm. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation

open QFTInfra.Foundation MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped ContDiff

/-- A nonzero smooth compactly supported velocity has arbitrarily large
integrated variation already on smooth, bounded magnetic cylinders. -/
theorem unbounded_cylindrical_response (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0) (M : ℝ) :
    ∃ (n : ℕ) (f : Fin n → RealTest) (G : (Fin n → ℝ) → ℝ),
      IsCompactFamily f ∧ ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ (∀ x, |G x| ≤ 1) ∧
      Integrable (fun ψ : TemperedField =>
        fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (wardTest Δ v (f i)))) μ.toMeasure ∧
      M < |∫ ψ : TemperedField,
        fderiv ℝ G (fun i => ψ (f i)) (fun i => ψ (wardTest Δ v (f i))) ∂μ.toMeasure| := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Variation
