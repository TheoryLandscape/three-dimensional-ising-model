module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation.Definition

/-! Local singularity under finite changes of the magnetic metric. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation

open QFTInfra.Foundation Filter MeasureTheory
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology ContDiff

/-- Unequal stretches at p distinguish the two laws on every neighborhood
of p, even with an arbitrary smooth positive scalar weight. The pullback
of each local test is part of the conclusion. -/
theorem mutually_singular_deformation (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (φ : Point 2 ≃ₜ Point 2) (hφ : ContDiff ℝ ∞ φ) (hi : ContDiff ℝ ∞ φ.symm)
    (a : Point 2 → ℝ) (ha : ContDiff ℝ ∞ a) (ha_pos : ∀ x, 0 < a x) (p : Point 2)
    (hd : ∃ e f : Point 2, radius e = 1 ∧ radius f = 1 ∧
      radius (fderiv ℝ φ p e) ≠ radius (fderiv ℝ φ p f))
    (U : Set (Point 2)) (hU : U ∈ 𝓝 p) :
    ∃ pull : Test U → RealTest,
      (∀ t y, pull t y = a (φ.symm y) * |(fderiv ℝ φ.symm y).det| * t.val (φ.symm y)) ∧
      (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ t.val)).MutuallySingular
        (μ.toMeasure.map (fun (ψ : TemperedField) (t : Test U) => ψ (pull t))) := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Deformation
