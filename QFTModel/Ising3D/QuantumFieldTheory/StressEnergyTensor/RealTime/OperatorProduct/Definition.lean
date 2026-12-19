module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Extension

/-! The first directional term in the magnetic operator product. -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology

variable {Λ : Type*} {n : ℕ}

/-- Two magnetic insertions at full separation r in the specified background. -/
def pair (Δ : ℝ) (K : SeparatedKernel Λ) (σ : Λ) (l : Fin n → Λ)
    (x : Config 2 n) (p e : Point 2) (r : ℝ) : ℂ :=
  (r ^ (2 * Δ) : ℝ) * K (n + 2) (Fin.cons σ (Fin.cons σ l))
    (Fin.cons (p + (r / 2) • e) (Fin.cons (p - (r / 2) • e) x))

/-- The component of the Euclidean stress along the magnetic pair. -/
def polarized (K : SeparatedKernel Λ) (τ : JointField.TensorLabel 2 Λ)
    (l : Fin n → Λ) (x : Config 2 n) (p e : Point 2) : ℂ :=
  ∑ i, ∑ j, ((e i * e j : ℝ) : ℂ) * stressComponent K τ l x p i j

/-- The small-distance threshold is common to the separated compact
set, the direction and every angular probability with second moment I/3. -/
def UniformLimit (Δ C : ℝ) (K : SeparatedKernel Λ) (σ : Λ)
    (τ : JointField.TensorLabel 2 Λ) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Λ) (S : Set (Point 2 × Config 2 n)), IsCompact S →
    (∀ p x, (p, x) ∈ S → Function.Injective (Fin.cons p x)) →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ p x, (p, x) ∈ S →
      ∀ e : Point 2, radius e = 1 → ∀ ω : Measure (Point 2), IsProbabilityMeasure ω →
        (∀ᵐ u ∂ω, radius u = 1) →
        (∀ i j : Fin 3, (∫ u, u i * u j ∂ω) = if i = j then (1 : ℝ) / 3 else 0) →
        Integrable (fun u => pair Δ K σ l x p u r) ω ∧
        ‖(pair Δ K σ l x p e r - (∫ u, pair Δ K σ l x p u r ∂ω)) / (r : ℂ) ^ 3 -
          ((-(3 * Δ) / (8 * Real.pi * C) : ℝ) : ℂ) * polarized K τ l x p e‖ < ε

/-- Each further joint field has a single continuation for all its words,
chosen before the background, its positions and the angular measures. -/
def ForEveryBackground {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointField 2 H Label) (Δ C : ℝ) : Prop :=
  ∀ (Λ : Type) (Y : JointField 2 H Λ) (σ : Λ) (τ : JointField.TensorLabel 2 Λ)
    (V : JointDistribution 2 Λ), ExtendsStress J Y σ τ V →
    ∃ K : SeparatedKernel Λ, IsContinuation V K ∧ UniformLimit Δ C K σ τ

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
end
