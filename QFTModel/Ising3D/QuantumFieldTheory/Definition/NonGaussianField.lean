module

public import QFTModel.Ising3D.QuantumFieldTheory.Definition

/-! Properties of the continuum field and its reconstruction, independent of
the choice of lattice spacings and field normalization. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory

open MeasureTheory Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

/-- The centered nonzero field of Ising I and the Wightman family reconstructed
from its moments. The two fourth-order conditions concern this same pair. -/
structure IsNonGaussianQuantumField (μ : FieldLaw) (R : WightmanFamily 2) : Prop where
  nonzero : IsNonzeroLaw μ
  centered : ∀ f : RealTest, (∫ ω : TemperedField, ω f ∂μ.toMeasure) = 0
  reconstruction : IsWightmanReconstruction μ R
  marginal : HasNonGaussianMarginal μ
  negative : HasNegativeFourthCumulants μ
  truncated : HasNonzeroTruncatedFourPoint R.W

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2}

/-- Restrict the full limit, including every mixed moment, to the prescribed mesh. -/
theorem IsFieldLimit.along_mesh (h : IsFieldLimit ν (𝓝[>] 0) id z μ)
    {a : ℕ → ℝ} (ha : IsVanishingMesh a) : IsFieldLimit ν atTop a z μ := by
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  refine ⟨⟨ht.eventually h.1.1, h.1.2.comp ht⟩, fun n f => ?_⟩
  obtain ⟨hi, hj, hm⟩ := h.2 n f
  exact ⟨hi, ht.eventually hj, hm.comp ht⟩

/-- A full limit with the continuum properties of Ising I supplies a QFT
subsequence with the very same law and reconstruction. -/
theorem IsNonGaussianQuantumField.is_subsequential_qft_limit
    (h : IsNonGaussianQuantumField μ R) (hl : IsFieldLimit ν (𝓝[>] 0) id z μ) :
    IsSubsequentialQFTLimit ν μ := by
  obtain ⟨a, _, ha, hzero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hm : IsVanishingMesh a := ⟨ha, hzero⟩
  exact ⟨⟨a, z, hm, hl.along_mesh hm⟩, h.centered, R, h.reconstruction⟩

end QFTModel.Ising3D.QuantumFieldTheory
