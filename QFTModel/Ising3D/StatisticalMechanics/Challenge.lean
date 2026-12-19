module

public import QFTModel.Ising3D.StatisticalMechanics.Definition.Bubble
public import QFTModel.Ising3D.StatisticalMechanics.Definition.Gibbs

/-! The critical state, its magnetization field and its lattice correlation functions. -/

@[expose] public section
namespace QFTModel.Ising3D.StatisticalMechanics

open Filter MeasureTheory
open scoped BigOperators Topology

/-! ## Critical state -/

/-- Exactly one spin law has the prescribed free-box cylinder limits at criticality.
The boundary condition is fixed here and the lattice spacing does not vary. -/
theorem exists_unique_critical_free_state :
    ∃! ν : ProbabilityMeasure SpinConfiguration, IsFreeBoundaryState criticalBeta ν := by
  sorry

/-- The critical free state is translation invariant and is the unique Gibbs
state among all laws on the infinite lattice. -/
theorem exists_unique_critical_gibbs_state :
    ∃ ν : CriticalState, IsTranslationInvariant ν.val ∧
      ∀ μ : ProbabilityMeasure SpinConfiguration, IsGibbsState criticalBeta μ ↔ μ = ν.val := by
  sorry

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
