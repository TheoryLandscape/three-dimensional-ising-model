module

public import QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField.Definition

/-! The six magnetization statements of the first Ising paper. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField

open Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

/-! ## Scaling limit -/

/-- A₁. Some critical free state, mesh and positive deterministic unit
give a nonzero scaling limit with Wightman reconstruction. -/
theorem exists_nonzero_qft_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (W : WightmanFamily 2), IsScalingLimit ν a z μ W := by
  sorry

/-- A₁′. Fix the mesh and the limiting field before choosing any variance
test. The new field unit acts in every Wightman degree. -/
theorem exists_nonzero_qft_limit_all_tests (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (W : WightmanFamily 2),
      IsScalingLimit ν a z μ W ∧ ∀ p : NormalizationTest,
        let c := (standardDeviation μ p)⁻¹
        0 < standardDeviation μ p ∧ ∃ T : WightmanFamily 2,
          IsQFTLimit ν p a (μ.map (fun ω => c • ω)) T ∧
          ∀ n f, T.W n f = (c : ℂ) ^ n * W.W n f := by
  sorry

/-- A₂. Every nonzero weak limit has mixed moment convergence and a
Wightman reconstruction along the original sequence in the given units. -/
theorem every_subsequential_limit_is_qft (ν : CriticalState) (a : ℕ → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) (ha : IsVanishingMesh a)
    (hw : Tendsto (fun j => rescaledFieldLaw ν (a j) (z (a j))) atTop (𝓝 μ))
    (hn : IsNonzeroLaw μ) : ∃ W : WightmanFamily 2, IsScalingLimit ν a z μ W := by
  sorry

/-! ## Non-Gaussianity -/

/-- B₁. One scaling limit and its reconstruction satisfy all three
non-Gaussianity conditions. -/
theorem exists_non_gaussian_qft_limit :
    ∃ (ν : CriticalState) (a : ℕ → ℝ) (z : ℝ → NormalizationFactor)
      (μ : FieldLaw) (W : WightmanFamily 2), IsNonGaussianScalingLimit ν a z μ W := by
  sorry

/-- B₁′. A single non-Gaussian limit works for every variance test.
The rescaled law and Wightman family retain all three conditions. -/
theorem exists_non_gaussian_qft_limit_all_tests (ν : CriticalState) :
    ∃ (a : ℕ → ℝ) (z : ℝ → NormalizationFactor) (μ : FieldLaw) (W : WightmanFamily 2),
      IsNonGaussianScalingLimit ν a z μ W ∧ ∀ p : NormalizationTest,
        let c := (standardDeviation μ p)⁻¹
        0 < standardDeviation μ p ∧ ∃ T : WightmanFamily 2,
          IsNonGaussianQFTLimit ν p a (μ.map (fun ω => c • ω)) T ∧
          ∀ n f, T.W n f = (c : ℂ) ^ n * W.W n f := by
  sorry

/-- B₂. Every nonzero weak limit in arbitrary positive units has the
non-Gaussian conclusions on the same law and reconstruction. -/
theorem every_subsequential_limit_is_non_gaussian_qft (ν : CriticalState) (a : ℕ → ℝ)
    (z : ℝ → NormalizationFactor) (μ : FieldLaw) (ha : IsVanishingMesh a)
    (hw : Tendsto (fun j => rescaledFieldLaw ν (a j) (z (a j))) atTop (𝓝 μ))
    (hn : IsNonzeroLaw μ) : ∃ W : WightmanFamily 2, IsNonGaussianScalingLimit ν a z μ W := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.MagnetizationField
