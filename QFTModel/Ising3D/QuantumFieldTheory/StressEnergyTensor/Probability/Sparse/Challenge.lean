module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse.Definition

/-! Separated stress correlations allow a mesh-dependent local realization
whose compact tests vanish with probability tending to one. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse

open QFTInfra.Foundation MeasureTheory Filter
open scoped Topology

/-- One nonnegative weight preserves all fixed-degree magnetic tests
at sufficiently fine meshes, simultaneously for every calibration.
Its support probability at one site is at most the fourth power of the mesh. -/
theorem exists_sparse_template (ν : CriticalState) :
    ∃ (r : ℝ → ℕ) (W : Weight), IsLocalWeight r W ∧
      (∀ a x, (∫ σ, W a σ x ∂ν.val.toMeasure) = 1) ∧
      (∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, ν.val.toMeasure.real {σ | W a σ x ≠ 0} ≤ a ^ 4) ∧
      ∀ ℓ : ℝ × ℝ, Matches ν ℓ r W ∧ Vanishes ν ℓ W := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Probability.Sparse
