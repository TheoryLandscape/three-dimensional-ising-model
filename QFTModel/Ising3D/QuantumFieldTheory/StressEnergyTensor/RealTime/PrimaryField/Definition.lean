module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition

/-!
# Local primary tensors at dimension one above their spin

One Euclidean tensor insertion at the origin is tested against arbitrary
finite products of the magnetic field. Only orientation-preserving maps
are used. The definition does not assign a radial state to the insertion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField

open QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction

/-- A list of coordinate indices for a tensor of rank ℓ. -/
abbrev Index (ℓ : ℕ) : Type := Fin ℓ → Fin 3

/-- One tensor at zero and n magnetic insertions, in Euclidean components. -/
abbrev Kernel (ℓ : ℕ) : Type :=
  (n : ℕ) → Index ℓ → Config 2 n → ℂ

/-- Reciprocal of the local length factor for a special conformal map. -/
def denominator (b x : Point 2) : ℝ :=
  1 - 2 * (b ⬝ᵥ x) + (b ⬝ᵥ b) * (x ⬝ᵥ x)

/-- The map fixes zero with identity differential. Its pole is excluded below. -/
def special (b x : Point 2) : Point 2 :=
  (denominator b x)⁻¹ • (x - (x ⬝ᵥ x) • b)

/-- The primary transformation laws for maps fixing the tensor insertion.
The scale dimension of the tensor is ℓ + 1 and each magnetic slot has
dimension Δ. No parity under spin flip or spatial reflection is specified. -/
structure IsPrimaryKernel (Δ : ℝ) (ℓ : ℕ) (K : Kernel ℓ) : Prop where
  symmetric : ∀ n (x : Config 2 n), Function.Injective x → (∀ i, x i ≠ 0) →
    ∀ v (π : Equiv.Perm (Fin ℓ)), K n (v ∘ π) x = K n v x
  tracefree : ∀ n (x : Config 2 n), Function.Injective x → (∀ i, x i ≠ 0) →
    ∀ (v : Index ℓ) (k l : Fin ℓ), k ≠ l →
      (∑ a : Fin 3, K n (Function.update (Function.update v k a) l a) x) = 0
  rotation : ∀ n (x : Config 2 n), Function.Injective x → (∀ i, x i ≠ 0) →
    ∀ (Q : Tensor), Q.transpose * Q = 1 → Q.det = 1 → ∀ v,
      K n v x = ∑ w : Index ℓ, ((∏ k, Q (w k) (v k) : ℝ) : ℂ) *
        K n w (fun i => Q.mulVec (x i))
  dilation : ∀ n (x : Config 2 n), Function.Injective x → (∀ i, x i ≠ 0) →
    ∀ r : ℝ, 0 < r → ∀ v, K n v x =
      (r ^ ((ℓ : ℝ) + 1 + (n : ℝ) * Δ) : ℝ) * K n v (fun i => r • x i)
  conformal : ∀ n (x : Config 2 n), Function.Injective x → (∀ i, x i ≠ 0) →
    ∀ b : Point 2, (∀ i, 0 < denominator b (x i)) → ∀ v, K n v x =
      ((∏ i, denominator b (x i) ^ (-Δ) : ℝ) : ℂ) * K n v (fun i => special b (x i))

variable {Λ : Type*}

/-- The one-tensor kernel is a Wick reading of the same joint
distribution. Negative times are listed in decreasing order and then
reversed in the vacuum word. A common shift puts the word in the
absolute forward tube. Each time index contributes one factor of minus i. -/
def Reads {ℓ : ℕ} (V : JointDistribution 2 Λ) (σ : Λ) (L : Index ℓ → Λ)
    (K : Kernel ℓ) : Prop :=
  ∀ (n : ℕ) (v : Index ℓ), ∃ F : ComplexConfig 2 (n + 1) → ℂ,
    DifferentiableOn ℂ F (forwardTube 2 (n + 1)) ∧
    HasBoundaryValue F (V (n + 1) (Fin.snoc (fun _ : Fin n => σ) (L v))) ∧
    ∀ x : Config 2 n, StrictMono (fun i => -(x i 0)) → (∀ i, x i 0 < 0) →
      ∀ a : Point 2, 0 < a 0 → (∀ i, 0 < (x i + a) 0) →
        F (wickRotate (Fin.snoc (fun i : Fin n => x i.rev + a) a)) =
          (∏ k, if v k = 0 then -Complex.I else 1) * K n v x

/-- A field vanishes on its entire joint domain, for every Schwartz
test. A primary kernel is the only information about the tensor beyond
joint field conditions and the physical action of translations. -/
def NoHigherSpin {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (J : JointField 2 H Label) (Δ : ℝ) : Prop :=
  ∀ (ℓ : ℕ), 3 ≤ ℓ →
    ∀ (Λ : Type) (Y : JointField 2 H Λ) (σ : Λ) (L : Index ℓ → Λ)
      (V : JointDistribution 2 Λ),
      Y.IsRegular → Y.IsLocal → Y.Represents V → JointSpectralSupport V →
      Y.adjoint σ = σ → (∀ v, Y.scalarVector σ v = J.scalarVector none v) →
      (∀ a : Point 2, ∃ U : H ≃ₗᵢ[ℂ] H, Y.Preserves U ∧ Y.Translates U a σ ∧
        ∀ v, Y.Translates U a (L v)) →
      (∃ K : Kernel ℓ, IsPrimaryKernel Δ ℓ K ∧ Reads V σ L K) →
      ∀ v (f : SchwartzMap (Point 2) ℂ), Y.act (L v) f = 0

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
end
