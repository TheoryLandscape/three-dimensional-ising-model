module

public import QFTModel.Ising3D.StatisticalMechanics.Definition.Bubble

/-! The three critical lattice estimates of the first Ising paper. -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics

open Filter
open scoped Topology

/-- SM1. The same positive constants bound the bubble at every integer
radius at least one. -/
theorem square_bubble (ν : CriticalState) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, 1 ≤ r →
      c * boxSusceptibility ν r ^ 2 / (r : ℝ) ^ 3 ≤ bubbleDiagram ν r ∧
      bubbleDiagram ν r ≤ C * boxSusceptibility ν r ^ 2 / (r : ℝ) ^ 3 := by
  sorry

/-- SM2. One comparison constant works for all four labeled sites,
including repeated sites. -/
theorem four_point_comparison (ν : CriticalState) :
    ∃ c > (0 : ℝ), ∀ x : Fin 4 → Site,
      let P := minimumPairingProduct ν x
      let J := -spinFourthCumulant ν x / 2
      c * P ≤ J ∧ J ≤ P := by
  sorry

/-- SM3. Each fixed quartet of nonzero nonnegative real Schwartz tests
has a positive fourth-cumulant gap at all sufficiently small real spacings. -/
theorem fourth_cumulant_gap (ν : CriticalState) (f : Fin 4 → NormalizationTest) :
    ∃ c > (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
      let Z := ∏ i, normalization ν (f i) a
      0 < Z ∧ c * Z ≤ -magnetizationFourthCumulant ν a f := by
  sorry

end QFTModel.Ising3D.StatisticalMechanics
