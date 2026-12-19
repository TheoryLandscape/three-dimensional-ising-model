module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition
public import Mathlib.Analysis.Complex.Isometry

/-!
# Joint observations of the same magnetic field and stress

Further components are allowed on another invariant domain of the same
Hilbert space. Real Lorentz boosts act through finitely many components
near zero rapidity for each label. No smooth action of the conformal
group on any additional field is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open scoped Topology

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace Boost

/-- Rotate the selected spatial unit vector onto the first spatial axis. -/
def rotate (v : Circle) : Tensor :=
  !![1, 0, 0; 0, (v : ℂ).re, (v : ℂ).im; 0, -(v : ℂ).im, (v : ℂ).re]

/-- Positive rapidity in the spatial direction v. -/
def matrix (v : Circle) (t : ℝ) : Tensor :=
  rotate v⁻¹ * !![Real.cosh t, Real.sinh t, 0; Real.sinh t, Real.cosh t, 0; 0, 0, 1] *
    rotate v

/-- A real spacetime transformation with a finite sum of field components. -/
def Transforms (Y : JointField 2 H Λ) (U : H ≃ₗᵢ[ℂ] H) (A : Tensor)
    (l : Λ) {m : ℕ} (k : Fin m → Λ) (d : Fin m → ℂ) : Prop :=
  ∀ f g : SchwartzMap (Point 2) ℂ, (∀ x, g x = f ((metricAdjoint A).mulVec x)) →
    ∀ x y : Y.domain, U x.val = y.val →
      U (Y.act l f x).val = ∑ b, d b • (Y.act (k b) g y).val

/-- Each label uses a finite set of components with coefficients analytic
near zero. The operator equality is only required at real rapidities. -/
def FiniteAction (Y : JointField 2 H Λ) (v : Circle) (U : ℝ → H ≃ₗᵢ[ℂ] H) (l : Λ) : Prop :=
  ∃ (m : ℕ) (k : Fin m → Λ) (D : Fin m → ℂ → ℂ),
    (∀ b, AnalyticAt ℂ (D b) 0) ∧
    ∀ᶠ t : ℝ in 𝓝 0, Transforms Y (U t) (matrix v t) l k (fun b => D b t)

/-- A common unitary for every component, with the specified action on
the original magnetic field and the two indices of the stress tensor. -/
def Marked (Y : JointField 2 H Λ) (σ : Λ) (τ : JointField.TensorLabel 2 Λ) : Prop :=
  ∀ v : Circle, ∃ U : ℝ → H ≃ₗᵢ[ℂ] H,
    (∀ t, Y.Preserves (U t) ∧ Y.TransformsScalar (U t) (matrix v t) σ ∧
      Y.TransformsTensor (U t) (matrix v t) τ) ∧
    ∀ l, FiniteAction Y v U l

end Boost

/-- Identify the original magnetic vectors and the action of one stress
component on each such vector. This fixes the normalization independently
of any additional field in the joint distribution. -/
structure ExtendsStress (J : JointField 2 H Label) (Y : JointField 2 H Λ) (σ : Λ)
    (τ : JointField.TensorLabel 2 Λ) (W : JointDistribution 2 Λ) : Prop where
  regular : Y.IsRegular
  locality : Y.IsLocal
  represents : Y.Represents W
  spectral : JointSpectralSupport W
  scalar : Y.adjoint σ = σ
  tensor : ∀ i j, Y.adjoint (τ i j) = τ i j
  magnetic : ∀ v, Y.scalarVector σ v = J.scalarVector none v
  stress : ∀ i j (f : SchwartzMap (Point 2) ℂ) (v : List RealTest),
    Y.vector ((τ i j, f) :: v.map (fun g => (σ, JointField.complexify g))) =
    J.vector ((stressLabel i j, f) :: v.map (fun g => (none, JointField.complexify g)))
  boosts : Boost.Marked Y σ τ

/-- Euclidean values with the given real-time component labels.
Only values at distinct points enter the definition and the conclusions. -/
abbrev SeparatedKernel (Λ : Type*) : Type _ :=
  (n : ℕ) → (Fin n → Λ) → Config 2 n → ℂ

/-- One analytic function of the distinct Euclidean points for every
label list, with the same values in every compatible ordering. -/
structure IsContinuation (W : JointDistribution 2 Λ) (K : SeparatedKernel Λ) : Prop where
  analytic : ∀ n l x, Function.Injective x → AnalyticAt ℝ (K n l) x
  permutation : ∀ n l x, Function.Injective x → ∀ e : Equiv.Perm (Fin n),
    K n (l ∘ e) (x ∘ e) = K n l x
  ordered : ∀ n l, ∃ F : ComplexConfig 2 n → ℂ,
    DifferentiableOn ℂ F (orderedTube n) ∧ HasBoundaryValue F (W n l) ∧
    ∀ x : Config 2 n, StrictMono (fun i => x i 0) → K n l x = F (wickRotate x)

/-- Read the Euclidean tensor at a marked point. Only the two new
indices are converted. All other labels stay in the real-time basis. -/
def stressComponent (K : SeparatedKernel Λ) (τ : JointField.TensorLabel 2 Λ)
    {n : ℕ} (l : Fin n → Λ) (x : Config 2 n) (p : Point 2) (i j : Fin 3) : ℂ :=
  (wickFactor i j)⁻¹ * K (n + 1) (Fin.cons (τ i j) l) (Fin.cons p x)

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
end
