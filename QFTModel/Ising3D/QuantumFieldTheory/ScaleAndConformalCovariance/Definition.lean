module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition.NonGaussianField
public import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel

/-! The field unit is fixed in the continuum by the two-point function.
Other lattice normalizations are compared along their original sequences. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

/-- Unit coefficient of the magnetic two-point function off the diagonal. -/
def HasUnitTwoPointFunction (Δ : ℝ) (K : CorrelationKernel) : Prop :=
  ∀ x y : Point 2, x ≠ y → K 2 ![x, y] = radius (x - y) ^ (-2 * Δ)

/-- One dimension governs the law under dilations and the smooth separated
correlations under similarities and inversion. The same kernels fix the field unit. -/
def IsNormalizedConformalField (μ : FieldLaw) (Δ : ℝ) : Prop :=
  IsScaleCovariant μ Δ ∧
    ∃ K : CorrelationKernel, RepresentsSeparatedMoments μ K ∧
      IsConformallyCovariant Δ K ∧ HasUnitTwoPointFunction Δ K

/-- Every nonzero weak limit determines a unique positive multiple of the
reference field. The multiplier is the limit of the ratios of lattice units.
All such limits have the same scaling dimension, and their reconstructions
use the same change of units in every degree. -/
def ClassifiesNonzeroLimits (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) : Prop :=
  ∀ (a : ℕ → ℝ) (w : ℝ → NormalizationFactor) (η : FieldLaw),
    IsVanishingMesh a → IsWeakFieldLimit ν atTop a w η → IsNonzeroLaw η →
    ∃ c : NormalizationFactor,
      Tendsto (fun j => (w (a j) : ℝ) / (z (a j) : ℝ)) atTop (𝓝 (c : ℝ)) ∧
      (∀ b : NormalizationFactor, η = μ.map (fun ω => (b : ℝ) • ω) ↔ b = c) ∧
      (∀ δ : ℝ, IsScaleCovariant η δ ↔ δ = Δ) ∧
      (∃ T : WightmanFamily 2, IsWightmanReconstruction η T) ∧
      ∀ T : WightmanFamily 2, IsWightmanReconstruction η T →
        ∀ n f, T.W n f = ((c : ℝ) : ℂ) ^ n * R.W n f

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ η : FieldLaw}
    {R T : WightmanFamily 2} {Δ δ : ℝ}

/-- Forget only the choice of two-point coefficient. -/
theorem IsNormalizedConformalField.is_conformal_field (h : IsNormalizedConformalField μ Δ) :
    IsConformalField μ Δ := by
  obtain ⟨hs, K, hK, hc, _⟩ := h
  exact ⟨hs, K, hK, hc⟩

/-- The comparison includes weak limits for which no moment convergence,
covariance or reconstruction was given in advance. -/
theorem ClassifiesNonzeroLimits.equal_up_to_rescaling (h : ClassifiesNonzeroLimits ν z μ R Δ)
    (hw : IsWeakSubsequentialLimit ν η) (hn : IsNonzeroLaw η) : EqualUpToRescaling μ η := by
  obtain ⟨a, w, ha, ht⟩ := hw
  obtain ⟨c, _, hscale, _⟩ := h a w η ha ht hn
  exact ⟨c, (hscale c).mpr rfl⟩

/-- Even a competing limit given only by weak convergence is conformal
with the reference dimension. Its kernels are obtained by changing units. -/
theorem ClassifiesNonzeroLimits.is_conformal_field (h : ClassifiesNonzeroLimits ν z μ R Δ)
    (hμ : IsNormalizedConformalField μ Δ) (hw : IsWeakSubsequentialLimit ν η)
    (hn : IsNonzeroLaw η) : IsConformalField η Δ := by
  obtain ⟨a, w, ha, ht⟩ := hw
  obtain ⟨c, _, hu, hd, _⟩ := h a w η ha ht hn
  obtain ⟨_, K, hK, hcov, _⟩ := hμ
  refine ⟨(hd Δ).mpr rfl, fun n x => (c : ℝ) ^ n * K n x, ?_, ?_⟩
  · rw [(hu c).mpr rfl]
    exact hK.rescale c
  · intro n x hx
    obtain ⟨hs, hi⟩ := hcov n x hx
    dsimp only
    constructor
    · intro Q v r hQ hr
      rw [hs Q v r hQ hr, mul_left_comm]
    · intro h0
      rw [hi h0, mul_left_comm]

/-- A positive change of field units preserving the unit two-point function is trivial. -/
theorem IsNormalizedConformalField.multiplier_eq_one
    (hμ : IsNormalizedConformalField μ Δ) (hη : IsNormalizedConformalField η Δ)
    {c : ℝ} (hc : 0 < c) (he : η = μ.map (fun ω => c • ω)) : c = 1 := by
  obtain ⟨_, K, hK, _, ku⟩ := hμ
  obtain ⟨_, L, hL, _, lu⟩ := hη
  let u : Point 2 := ![1, 0, 0]
  have hu : u ≠ 0 := by
    intro h
    have := congrFun h 0
    norm_num [u] at this
  have hi : Function.Injective ![u, (0 : Point 2)] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hr : radius (u - 0) = 1 := by norm_num [radius, u, Fin.sum_univ_succ]
  have h := hK.eq_of_rescale hL c he hi
  rw [lu u 0 hu, ku u 0 hu, hr, Real.one_rpow, mul_one] at h
  nlinarith

/-- With the two-point coefficient fixed, even a weak subsequential limit
has the same law, dimension and reconstructed family as the reference field. -/
theorem ClassifiesNonzeroLimits.eq_of_normalized (h : ClassifiesNonzeroLimits ν z μ R Δ)
    (hμ : IsNormalizedConformalField μ Δ) (hw : IsWeakSubsequentialLimit ν η)
    (hn : IsNonzeroLaw η) (hη : IsNormalizedConformalField η δ)
    (hT : IsWightmanReconstruction η T) : η = μ ∧ δ = Δ ∧ T = R := by
  obtain ⟨a, w, ha, ht⟩ := hw
  obtain ⟨c, _, hu, hd, _, hW⟩ := h a w η ha ht hn
  have he := (hu c).mpr rfl
  obtain rfl := (hd δ).mp hη.1
  have hc := hμ.multiplier_eq_one hη c.property he
  have heq : η = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [he, ProbabilityMeasure.toMeasure_map, hc]
    simp only [one_smul]
    exact Measure.map_id
  have hwr : T.W = R.W := by
    funext n f
    simpa [hc] using hW T hT n f
  refine ⟨heq, rfl, ?_⟩
  cases T
  cases R
  cases hwr
  rfl

/-- There is exactly one normalized triple among all nonzero weak limits,
even when comparison is allowed with a limit along just one sequence.
Neither the lattice multiplier nor a kernel extension is part of the triple. -/
theorem ClassifiesNonzeroLimits.exists_unique_normalized
    (h : ClassifiesNonzeroLimits ν z μ R Δ) (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hq : IsNonGaussianQuantumField μ R) (hc : IsNormalizedConformalField μ Δ) :
    ∃! p : FieldLaw × ℝ × WightmanFamily 2,
      let (η, δ, T) := p
      IsWeakSubsequentialLimit ν η ∧ IsNonzeroLaw η ∧
        IsNormalizedConformalField η δ ∧ IsWightmanReconstruction η T := by
  obtain ⟨⟨a, w, ha, ht⟩, _⟩ := hq.is_subsequential_qft_limit hl
  refine ⟨(μ, Δ, R), ⟨⟨a, w, ha, ht.1⟩, hq.nonzero, hc, hq.reconstruction⟩, ?_⟩
  rintro ⟨η, δ, T⟩ ⟨hw, hn, hη, hT⟩
  obtain ⟨rfl, rfl, rfl⟩ := h.eq_of_normalized hc hw hn hη hT
  rfl

end QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance
end
