module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Definition

/-! Entropy cost of a compact displacement in the magnetic probability law. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy

open QFTInfra.Foundation MeasureTheory Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

/-- No centered variable with finite L log L moment can realize all
two-magnetic responses of a nonzero smooth compact displacement. -/
theorem no_integrable_score (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0) :
    ¬ ∃ Y : TemperedField → ℝ, Integrable Y μ.toMeasure ∧
      Integrable (fun φ => |Y φ| * Real.log (1 + |Y φ|)) μ.toMeasure ∧
      (∫ φ, Y φ ∂μ.toMeasure) = 0 ∧
      ∀ f g : RealTest, IsCompactFamily ![f, g] →
        (∫ φ, Y φ * (φ f * φ g) ∂μ.toMeasure) = response μ Δ v f g := by
  sorry

/-- Every centered lattice realization has diverging L log L moment
even when only the mixed limits with magnetic pairs are requested. -/
theorem tendsto_score_entropy (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (v : Fin 3 → RealTest) (hv : IsCompactFamily v) (hn : v ≠ 0)
    (Y : ℝ → SpinConfiguration → ℝ)
    (hY : ∀ᶠ a in 𝓝[>] (0 : ℝ), Integrable (Y a) ν.val.toMeasure ∧
      Integrable (fun σ => |Y a σ| * Real.log (1 + |Y a σ|)) ν.val.toMeasure ∧
      (∫ σ, Y a σ ∂ν.val.toMeasure) = 0)
    (hw : ∀ f g : RealTest, IsCompactFamily ![f, g] →
      Tendsto (fun a => ∫ σ, Y a σ * (((z a : ℝ) * rawMagnetization a σ f) *
        ((z a : ℝ) * rawMagnetization a σ g)) ∂ν.val.toMeasure)
        (𝓝[>] 0) (𝓝 (response μ Δ v f g))) :
    Tendsto (fun a => ∫ σ, |Y a σ| * Real.log (1 + |Y a σ|) ∂ν.val.toMeasure)
      (𝓝[>] 0) atTop := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Entropy
