module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template.Definition
public import Mathlib.Probability.Moments.Variance

/-! Anti-concentration for arbitrary fixed local lattice stresses. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template

open QFTInfra.Foundation MeasureTheory Filter ProbabilityTheory
open scoped Topology

/-- The variance has volume order and the probability of any bounded interval
vanishes uniformly under deterministic shifts of its center. -/
theorem fixed_template_fluctuation (ν : CriticalState) (B : SpinConfiguration → Site → Tensor)
    (r : ℕ) (C : ℝ) (H : Point 2 → Tensor) (hB : IsFixed ν B r) (hm : HasMoving ν B C) (hC : 0 < C)
    (hH : IsTensorTest H) (hs : HasShear H) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ variance (templateSum B H a) ν.val.toMeasure ∧
      variance (templateSum B H a) ν.val.toMeasure ≤ M / a ^ 3 ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |templateSum B H a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) := by
  sorry

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Covariance.Template
